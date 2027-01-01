import Mathlib.Algebra.CharP.Algebra
import Proof.Certificates

namespace BCMacdonald.Generic
open Finset Symmetric
noncomputable section

theorem value_natCast {F : Type*} [Field F] (φ : R →+* F) (n : ℕ) :
    ValueAt φ (n : K) (n : F) := by
  simpa using value_embed φ (n : R)

theorem value_dualRow {F : Type*} [Field F] [CharZero F] {φ : R →+* F}
    {a b : K} {u v : F} {x : ℕ → K} {y : ℕ → F}
    (ha : ValueAt φ a u) (hb : ValueAt φ b v) (hu : Kernel.UnitsAt u)
    (hx : ∀ i, ValueAt φ (x i) (y i)) (n : ℕ) :
    ValueAt φ (dualRow a b x n) (dualRow u v y n) := by
  letI : CharZero K := charZero_of_injective_ringHom embed_injective
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [dualRow_base] using (value_one φ)
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hterms (i : ℕ) (hi : i ∈ Finset.range n) :
          ValueAt φ
            (dualRow a b x i * (Shifts.scale b a (n-i) * x (n-i-1)))
            (dualRow u v y i * (Shifts.scale v u (n-i) * y (n-i-1))) := by
        have hi' : i < n := Finset.mem_range.mp hi
        have hrow := ih i hi'
        have hnum : ValueAt φ (1 - b^(n-i)) (1 - v^(n-i)) :=
          (value_one φ).sub (hb.pow (n-i))
        have hden : ValueAt φ (1 - a^(n-i)) (1 - u^(n-i)) :=
          (value_one φ).sub (ha.pow (n-i))
        have hscale : ValueAt φ (Shifts.scale b a (n-i))
            (Shifts.scale v u (n-i)) := by
          unfold Shifts.scale
          exact hnum.div hden (hu (n-i) (by omega))
        exact hrow.mul (hscale.mul (hx (n-i-1)))
      have hsum := value_sum (Finset.range n)
          (fun i => dualRow a b x i * (Shifts.scale b a (n-i) * x (n-i-1)))
          (fun i => dualRow u v y i * (Shifts.scale v u (n-i) * y (n-i-1)))
          (fun i hi => hterms i hi)
      rw [← dualRow_newton a b x n, ← dualRow_newton u v y n] at hsum
      have hnval := value_natCast φ n
      have hn0 : n ≠ 0 := by omega
      have hdiv := hsum.div hnval (Nat.cast_ne_zero.mpr hn0)
      convert hdiv using 1 <;> field_simp [Nat.cast_ne_zero.mpr hn0]

end
end BCMacdonald.Generic

namespace BCMacdonald.Generic
open Ward MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {φ : R →+* F}

/-- Simultaneous finite Laurent expressions at a partial specialization. -/
inductive ValueLaurent (φ : R →+* F) :
    AddMonoidAlgebra K ℤ → AddMonoidAlgebra F ℤ → Prop
  | zero : ValueLaurent φ 0 0
  | single {c d} (h : ValueAt φ c d) (k : ℤ) :
      ValueLaurent φ (lc c * lp k) (lc d * lp k)
  | add {a b c d} : ValueLaurent φ a b → ValueLaurent φ c d → ValueLaurent φ (a+c) (b+d)

namespace ValueLaurent
variable {a c : AddMonoidAlgebra K ℤ} {b d : AddMonoidAlgebra F ℤ}

theorem scalar {u : K} {v : F} (h : ValueAt φ u v) : ValueLaurent φ (lc u) (lc v) := by
  simpa only [lp_zero,mul_one] using ValueLaurent.single h 0

theorem power (φ : R →+* F) (k : ℤ) : ValueLaurent φ (lp k) (lp k) := by
  simpa only [map_one,one_mul] using ValueLaurent.single (value_one φ) k

theorem one (φ : R →+* F) : ValueLaurent φ 1 1 := power φ 0

theorem mul (ha : ValueLaurent φ a b) (hc : ValueLaurent φ c d) :
    ValueLaurent φ (a*c) (b*d) := by
  induction ha with
  | zero => rw [zero_mul,zero_mul]; exact .zero
  | add _ _ h g => rw [add_mul,add_mul]; exact h.add g
  | single h k =>
    induction hc with
    | zero => rw [mul_zero,mul_zero]; exact .zero
    | add _ _ p q => rw [mul_add,mul_add]; exact p.add q
    | single g j =>
      rw [mul_mul_mul_comm,mul_mul_mul_comm (lc (_ : F)) (lp k),
        ← map_mul,← map_mul,lp_mul,lp_mul]
      exact .single (h.mul g) _

theorem sub (ha : ValueLaurent φ a b) (hc : ValueLaurent φ c d) :
    ValueLaurent φ (a-c) (b-d) := by
  have H := scalar ((value_zero φ).sub (value_one φ))
  rw [map_sub,map_sub,map_zero,map_zero,map_one,map_one,zero_sub,zero_sub] at H
  have H' := H.mul hc
  have negC : (-1 : AddMonoidAlgebra K ℤ) * c = -c := by exact neg_one_mul c
  change ValueLaurent φ ((-1 : AddMonoidAlgebra K ℤ) * c) ((-1 : AddMonoidAlgebra F ℤ) * d) at H'
  rw [negC,neg_one_mul] at H'
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact ha.add H'

theorem pow (h : ValueLaurent φ a b) (k : ℕ) : ValueLaurent φ (a^k) (b^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact one φ
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum {ι : Type*} (s : Finset ι) (u : ι → AddMonoidAlgebra K ℤ)
    (v : ι → AddMonoidAlgebra F ℤ) (h : ∀ i, ValueLaurent φ (u i) (v i)) :
    ValueLaurent φ (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .zero
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (h i).add ih

theorem boundary {u v : F} (hq : ValueAt φ q u) (ht : ValueAt φ t v) (e : ℕ) :
    ValueLaurent φ (boundaryL q t e) (boundaryL u v e) := by
  have A := power φ (-1)
  have B := one φ
  have H (n : ℕ) := B.sub ((scalar ht).mul (A.pow n))
  unfold boundaryL
  split
  · exact ((B.sub ((scalar ht).mul A)).mul (B.add A)).mul (B.sub ((scalar hq).mul (A.pow 2)))
  · exact (H 2).mul (B.sub ((scalar (hq.mul ht)).mul (A.pow 2)))

theorem numerator {u : F} (hq : ValueAt φ q u) (r : ℕ) :
    ValueLaurent φ (powerNumerL q r) (powerNumerL u r) := by
  unfold powerNumerL
  exact (power φ 1).mul (sum _ _ _ fun j =>
    ((power φ 1).pow j).mul (((scalar hq).mul (power φ (-1))).pow (r-1-j)))

end ValueLaurent

end
end BCMacdonald.Generic

namespace BCMacdonald.Generic
open Ward MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {φ : R →+* F}

def OnLevels (P : ℕ → Prop) : Prop :=
  ∃ s : Finset R, (∀ p ∈ s, p ≠ 0) ∧ ∀ m : ℕ, 0 < m →
    (∀ p ∈ s, p.eval (Polynomial.X^m) ≠ 0) → P m

theorem OnLevels.of_all {P : ℕ → Prop} (h : ∀ m, 0 < m → P m) : OnLevels P :=
  ⟨∅,by simp,fun m hm _ => h m hm⟩

theorem OnLevels.combine {P Q W : ℕ → Prop} (h : OnLevels P) (k : OnLevels Q)
    (u : ∀ m, 0 < m → P m → Q m → W m) : OnLevels W := by
  classical
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨r,hr,k⟩ := k
  refine ⟨s ∪ r,fun p hp => (mem_union.mp hp).elim (hs p) (hr p), ?_⟩
  intro m hm ok
  exact u m hm (h m hm (fun p hp => ok p (mem_union_left _ hp)))
    (k m hm (fun p hp => ok p (mem_union_right _ hp)))

theorem levels_scalar (c : K) : OnLevels (fun m => ∃ a, ValueAt (atLevel m) c a) := by
  classical
  obtain ⟨d,hd,h⟩ := value_eventually c
  exact ⟨{d},by simpa using hd,fun m _ ok => h m (ok d (mem_singleton_self _))⟩

inductive ValueTest (φ : R →+* F) : MvPolynomial ℕ K → MvPolynomial ℕ F → Prop
  | scalar {a b} : ValueAt φ a b → ValueTest φ (C a) (C b)
  | add {a b u v} : ValueTest φ a b → ValueTest φ u v → ValueTest φ (a+u) (b+v)
  | step {f g} : ValueTest φ f g → ∀ i, ValueTest φ (f*X i) (g*X i)

theorem levels_test (f : MvPolynomial ℕ K) :
    OnLevels (fun m => ∃ g, ValueTest (atLevel m) f g) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨s,hs,h⟩ := levels_scalar c
    refine ⟨s,hs,fun m hm ok => ?_⟩
    obtain ⟨a,ha⟩ := h m hm ok
    exact ⟨_,.scalar ha⟩
  | add f g hf hg =>
    apply hf.combine hg
    rintro m _ ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,hu.add hv⟩
  | mul_X f i hf =>
    obtain ⟨s,hs,h⟩ := hf
    refine ⟨s,hs,fun m hm ok => ?_⟩
    obtain ⟨g,hg⟩ := h m hm ok
    exact ⟨_,hg.step i⟩

theorem ValueTest.deleted {f : MvPolynomial ℕ K} {g : MvPolynomial ℕ F}
    (h : ValueTest φ f g) {x : ℕ → K} {y : ℕ → F} (hx : ∀ i, ValueAt φ (x i) (y i)) :
    ValueLaurent φ (liftDeleted x f) (liftDeleted y g) := by
  induction h with
  | scalar h => rw [liftDeleted,liftDeleted,eval₂Hom_C,eval₂Hom_C]; exact .scalar h
  | add _ _ h k => rw [map_add,map_add]; exact h.add k
  | step h i ih =>
    rw [map_mul,map_mul]
    apply ih.mul
    rw [liftDeleted,liftDeleted,eval₂Hom_X',eval₂Hom_X']
    exact (((ValueLaurent.scalar (hx (i+1))).sub
      ((ValueLaurent.power φ 1).pow _))).sub ((ValueLaurent.power φ (-1)).pow _)

end
end BCMacdonald.Generic

namespace BCMacdonald.Generic
open Ward Symmetric
noncomputable section

variable {F : Type*} [Field F] {φ : R →+* F}

theorem value_pairCorrection {a : K} {v : F} (h : ValueAt φ a v) (n : ℕ) :
    ValueAt φ (pairCorrection a n) (pairCorrection v n) := by
  unfold pairCorrection
  split
  · exact h.pow _
  · exact value_zero _

variable [CharZero F] {x : ℕ → K} {y : ℕ → F} {v w : F} {T : K}

theorem value_evenTail {a : K} (h : ValueAt φ a v)
    (hx : ∀ i, ValueAt φ (x i) (y i)) (n : ℕ) :
    ValueAt φ (evenTail a (dualRow 0 a (fun k => x (k+1))) n)
      (evenTail v (dualRow 0 v (fun k => y (k+1))) n) := by
  have hz : Kernel.UnitsAt (0:F) := by
    intro i hi
    rw [zero_pow hi.ne',sub_zero]
    exact one_ne_zero
  unfold evenTail
  refine value_sum _ _ _ fun j _ => (h.pow j).mul ?_
  exact value_dualRow (value_zero φ) h hz (fun i => hx (i+1)) _

theorem value_corrected (h : ValueAt φ t v) (hr : v ≠ 0) (h1 : v ≠ 1)
    (hT : ValueAt φ T w) (hx : ∀ i, ValueAt φ (x i) (y i)) (k : ℤ) :
    ValueAt φ (correctedMode x t T k) (correctedMode y v w k) := by
  have ht1 : t ≠ 1 := by
    intro he
    rw [he] at h
    exact h1 (h.unique (value_one φ))
  rw [correctedMode_parts x parameters.t_ne ht1,correctedMode_parts y hr h1]
  have z := value_zero φ
  cases k with
  | ofNat n =>
    exact ((value_evenTail h hx n).sub z).sub (hT.mul (value_pairCorrection h n))
  | negSucc n =>
    cases n with
    | zero => exact (z.sub z).sub (hT.mul z)
    | succ n =>
      have hi := h.inv hr
      have g := ((hT.pow 2).div h hr).mul (value_evenTail hi hx n)
      simp only [infinityMode, originMode, correctionMode]
      simpa only [zero_sub] using (z.sub (z.sub g)).sub (hT.mul ((value_pairCorrection hi n).div h hr))

theorem ValueLaurent.mode {a : AddMonoidAlgebra K ℤ} {b : AddMonoidAlgebra F ℤ}
    (ha : ValueLaurent φ a b) (h : ValueAt φ t v) (hr : v ≠ 0) (h1 : v ≠ 1)
    (hT : ValueAt φ T w) (hx : ∀ i, ValueAt φ (x i) (y i)) :
    ValueAt φ (modeMap x t T a) (modeMap y v w b) := by
  induction ha with
  | zero => rw [map_zero,map_zero]; exact value_zero _
  | add _ _ p q => rw [map_add,map_add]; exact p.add q
  | single hc k =>
    rw [modeMap_lc_mul,modeMap_lc_mul,modeMap_lp,modeMap_lp]
    exact hc.mul (value_corrected h hr h1 hT hx k)

end
end BCMacdonald.Generic

namespace BCMacdonald.Generic
open Ward MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {φ : R →+* F}

theorem value_powerInput {x : ℕ → K} {y : ℕ → F} (h : ∀ i, ValueAt φ (x i) (y i)) :
    ∀ i, ValueAt φ (powerInput x i) (powerInput y i) := by
  intro i
  cases i with
  | zero => exact value_zero φ
  | succ i => exact h i

theorem ValueTest.row [CharZero F] {f : MvPolynomial ℕ K} {g : MvPolynomial ℕ F}
    (h : ValueTest φ f g) {x : ℕ → K} {y : ℕ → F} (hx : ∀ i, ValueAt φ (x i) (y i))
    {u v : F} (hq : ValueAt φ q u) (ht : ValueAt φ t v) (hr : v ≠ 0) (h1 : v ≠ 1)
    (n e r : ℕ) :
    ValueAt φ (eval x (polynomialRow q t (t^n) (boundaryL q t e) r f))
      (eval y (polynomialRow u v (v^n) (boundaryL u v e) r g)) := by
  rw [eval_polynomialRow,eval_polynomialRow]
  have hp := value_powerInput hx
  have H := ((ValueLaurent.boundary hq ht e).mul
    (ValueLaurent.numerator hq r)).mul (h.deleted hp)
  exact H.mode ht hr h1 (ht.pow n) hp

def testSum (a d : F) (n e : ℕ) (l : List (ℕ × MvPolynomial ℕ F)) :=
  (l.map fun v => polynomialRow a d (d^n) (boundaryL a d e) (v.1+1) v.2).sum

theorem series_ne_one (m : ℕ) (hm : 0 < m) : qSeries^m ≠ 1 := by
  intro he
  exact Quadratic.qSeries_units m hm (sub_eq_zero.mpr he.symm)

theorem half_charZero : CharZero Half :=
  (RingHom.charZero_iff (evenSeries.comp (PowerSeries.C (R := ℚ))).injective).mp inferInstance

attribute [local instance] half_charZero

theorem levels_rows (n e : ℕ) (l : List (ℕ × MvPolynomial ℕ K)) :
    OnLevels (fun m => ∃ k, ∀ (x : ℕ → K) (y : ℕ → Half),
      (∀ i, ValueAt (atLevel m) (x i) (y i)) →
      ValueAt (atLevel m) (eval x (testSum q t n e l))
        (eval y (testSum qSeries (qSeries^m) n e k))) := by
  induction l with
  | nil =>
    apply OnLevels.of_all
    intro m _
    exact ⟨[],fun x y _ => by simpa [testSum] using value_zero (atLevel m)⟩
  | cons a l ih =>
    apply (levels_test a.2).combine ih
    rintro m hm ⟨g,hg⟩ ⟨k,hk⟩
    refine ⟨(a.1,g)::k,fun x y hx => ?_⟩
    simp only [testSum,List.map_cons,List.sum_cons,map_add]
    exact (hg.row hx (value_q m) (value_t m) (pow_ne_zero _ even_X_ne)
      (series_ne_one m hm) n e _).add (hk x y hx)

end
end BCMacdonald.Generic
