import Mathlib.Algebra.Polynomial.AlgebraMap
import Proof.SpecializedRows

/-! The rectangular bound in the paper has distinct box factors.
In the coordinates x = U/U* and y = V/V* each factor depends on xy.
Any finite set of such boxes gives at most a simple pole. -/
namespace BCMacdonald.Pole
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

def UnitAt (d : K[X][X]) : Prop := (vertical d).eval 1 ≠ 0

def Simple (d : K[X][X]) : Prop := UnitAt d ∨
  ∃ e : K[X][X], UnitAt e ∧ d = (1 - C X * X) * e

def boxFactor (q t D : K) (ij : ℕ × ℕ) : K[X][X] :=
  1 - C (C (D * q^ij.2 * (t⁻¹)^ij.1) * X) * X

def surfaceDen (q t D : K) (s : Finset (ℕ × ℕ)) :=
  ∏ ij ∈ s, boxFactor q t D ij

theorem box_at_one (q t D : K) (ij : ℕ × ℕ) :
    (vertical (boxFactor q t D ij)).eval 1 =
      1 - D * q^ij.2 * (t⁻¹)^ij.1 := by
  simp [vertical, boxFactor]

theorem surface_unit (q t D : K) (s : Finset (ℕ × ℕ))
    (ok : ∀ ij ∈ s, 1 - D * q^ij.2 * (t⁻¹)^ij.1 ≠ 0) :
    UnitAt (surfaceDen q t D s) := by
  unfold UnitAt vertical surfaceDen
  rw [eval_prod, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact (box_at_one q t D i).symm ▸ ok i hi

theorem surface_simple {q t : K} (p : Parameters q t) (k l d : ℕ)
    (s : Finset (ℕ × ℕ)) :
    Simple (surfaceDen q t (Grid.poleValue q t k l d) s) := by
  let D := Grid.poleValue q t k l d
  have coord (i : ℕ × ℕ) : 1 - D * q^i.2 * (t⁻¹)^i.1 = 0 ↔
      1+i.2 = l ∧ 2*k = d+i.1 := by
    simpa only [D, Grid.poleValue, pow_one] using Grid.factor_eq_iff p 1 (2*k) l d i.1 i.2
  by_cases bad : ∃ i ∈ s, 1 - D * q^i.2 * (t⁻¹)^i.1 = 0
  · obtain ⟨i,hi,hb⟩ := bad
    right
    refine ⟨surfaceDen q t D (s.erase i), surface_unit _ _ _ _ ?_, ?_⟩
    · intro j hj hz
      have ne := (Finset.mem_erase.mp hj).1
      obtain ⟨a,b⟩ := (coord i).mp hb
      obtain ⟨c,f⟩ := (coord j).mp hz
      exact ne (Prod.ext (by omega) (by omega))
    · have bf : boxFactor q t D i = 1 - C X * X := by
        rw [boxFactor, ← sub_eq_zero.mp hb, map_one, one_mul]
      exact (Finset.mul_prod_erase s (boxFactor q t D) hi).symm.trans
        (congrArg (fun z => z * surfaceDen q t D (s.erase i)) bf)
  · exact Or.inl (surface_unit q t D s (fun i hi hz => bad ⟨i,hi,hz⟩))

theorem Simple.mul_unit {d u : K[X][X]} (hs : Simple d) (hu : UnitAt u) :
    Simple (d*u) := by
  have h (e : K[X][X]) (he : UnitAt e) : UnitAt (e*u) := by
    unfold UnitAt vertical at *
    rw [eval_mul, eval_mul]
    exact mul_ne_zero he hu
  rcases hs with hd | ⟨e,he,rfl⟩
  · exact Or.inl (h d hd)
  · exact Or.inr ⟨_,h e he,mul_assoc _ _ _⟩

theorem Value.eval_eq {p d : K[X]} {a : K} (h : Value p d a) :
    p.eval 1 = a * d.eval 1 := by
  obtain ⟨u,v,hv,eq,uv⟩ := h
  have e := congrArg (eval (1 : K)) eq
  rw [eval_mul, eval_mul, uv, mul_right_comm a] at e
  exact mul_right_cancel₀ hv e

theorem regular_diagonal {p d : K[X][X]} {a : K} (hd : UnitAt d)
    (hx : Value (vertical p) (vertical d) a) : Value (diag p) (diag d) a := by
  refine ⟨diag p, diag d, ?_, rfl, ?_⟩
  · rw [(at_one d).1]; exact hd
  · rw [(at_one p).1, (at_one d).1, hx.eval_eq]

/-- At a regular point the two values agree. At a simple pole their
average gives the diagonal value by polynomial cancellation. -/
theorem Simple.transfer [NeZero (2 : K)] {p d : K[X][X]} {a b : K} (hd : Simple d)
    (hx : Value (vertical p) (vertical d) a) (hy : Value (horizontal p) (horizontal d) b) :
    Value (diag p) (diag d) ((a+b)/2) := by
  rcases hd with hu | ⟨e,he,rfl⟩
  · have eq := hy.eval_eq
    rw [(at_one p).2, (at_one d).2, hx.eval_eq] at eq
    have same := mul_right_cancel₀ hu eq
    rw [← same, ← mul_two, mul_div_cancel_right₀ a two_ne_zero]
    exact regular_diagonal hu hx
  · have v : vertical ((1 - C X * X)*e) = (1-X)*vertical e := by simp [vertical]
    have w : horizontal ((1 - C X * X)*e) = (1-X)*horizontal e := by simp [horizontal]
    have z : diag ((1 - C X * X)*e) = (1-X^2)*diag e := by simp [diag, pow_two]
    rw [v] at hx
    rw [w] at hy
    rw [z]
    exact diagonal_value p e he hx hy

end
end BCMacdonald.Pole

/-! Clear the negative powers of the outer variable introduced by
b₃ ↦ b₃ y/x, using a single power of x on all three paths. -/
namespace BCMacdonald.Ward
open Pole Grid Polynomial
noncomputable section

variable {K : Type*} [Field K]

variable {a b c d e f : Frac K}

def SurfaceTriple (a b c : Frac K) : Prop :=
  ∃ (n : ℕ) (p : K[X][X]), incl (vertical p) = a ∧
    incl (horizontal p) = b * incl X ^ n ∧ incl (diag p) = c * incl X ^ n

theorem SurfaceTriple.add (h : SurfaceTriple a b c) (k : SurfaceTriple d e f) :
    SurfaceTriple (a+d) (b+e) (c+f) := by
  obtain ⟨n,p,hp,hq,hr⟩ := h
  obtain ⟨m,r,hs,ht,hu⟩ := k
  refine ⟨n+m,p*X^m + r*X^n,?_,?_,?_⟩
  · unfold vertical at *
    simp only [eval_add,eval_mul,eval_pow,eval_X,one_pow,mul_one,map_add,hp,hs]
  · unfold horizontal at *
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,
      map_add,map_mul,map_pow,hq,ht,pow_add]
    ring
  · unfold diag at *
    simp only [eval_add,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow,hr,hu,pow_add]
    ring

theorem SurfaceTriple.mul (h : SurfaceTriple a b c) (k : SurfaceTriple d e f) :
    SurfaceTriple (a*d) (b*e) (c*f) := by
  obtain ⟨n,p,hp,hq,hr⟩ := h
  obtain ⟨m,r,hs,ht,hu⟩ := k
  refine ⟨n+m,p*r,?_,?_,?_⟩
  · unfold vertical at *
    rw [eval_mul,map_mul,hp,hs]
  · unfold horizontal at *
    rw [Polynomial.map_mul,map_mul,hq,ht,pow_add,mul_mul_mul_comm]
  · unfold diag at *
    rw [eval_mul,map_mul,hr,hu,pow_add,mul_mul_mul_comm]

theorem surface_const (x : K) : SurfaceTriple (liftK x) (liftK x) (liftK x) := by
  refine ⟨0,C (C x),?_,?_,?_⟩ <;> simp [vertical,horizontal,diag,liftK]

theorem surface_x (K : Type*) [Field K] : SurfaceTriple (1 : Frac K) (incl X) (incl X) := by
  refine ⟨0,X,?_,?_,?_⟩ <;> simp [vertical,horizontal,diag]

theorem surface_ratio (K : Type*) [Field K] :
    SurfaceTriple (incl (X : K[X])) (incl X)⁻¹ 1 := by
  have hn := incl_ne (X_ne_zero (R := K))
  refine ⟨1,C X,?_,?_,?_⟩ <;> simp [vertical,horizontal,diag,hn]

end
end BCMacdonald.Ward

namespace BCMacdonald.Pole
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

theorem Value.toRegular {p d : K[X]} {a : K} {f : Frac K}
    (hv : Value p d a) (hd : d ≠ 0) (he : f * incl d = incl p) : Regular f a := by
  obtain ⟨u,v,hvne,hrel,hval⟩ := hv
  have hdincl : incl d ≠ 0 := by
    intro hz
    apply hd
    apply incl_injective
    simpa using hz
  have hcancel : f * incl v = incl u := by
    apply mul_right_cancel₀ hdincl
    calc
      (f * incl v) * incl d = (f * incl d) * incl v := by ring
      _ = incl p * incl v := by rw [he]
      _ = incl (p*v) := by rw [map_mul]
      _ = incl (u*d) := by rw [hrel]
      _ = incl u * incl d := by rw [map_mul]
  exact ⟨u,v,hvne,hcancel,hval⟩

theorem surface_no_pole {q t : K} (p : Parameters q t) {k l δ : ℕ}
    (h : 2*k < δ ∨ l = 0) (s : Finset (ℕ × ℕ)) :
    UnitAt (surfaceDen q t (Grid.poleValue q t k l δ) s) := by
  apply surface_unit
  intro ij hij hz
  have he := (Grid.factor_eq_iff p 1 (2*k) l δ ij.1 ij.2).mp (by
    simpa only [Grid.poleValue, pow_one] using hz)
  rcases h with hgap | hl
  · omega
  · omega

theorem UnitAt.mul {u v : K[X][X]} (hu : UnitAt u) (hv : UnitAt v) : UnitAt (u*v) := by
  unfold UnitAt vertical at *
  rw [eval_mul, eval_mul]
  exact mul_ne_zero hu hv

end
end BCMacdonald.Pole

namespace BCMacdonald.Ward
open Pole Grid Polynomial
noncomputable section

variable {K : Type*} [Field K]

variable (T : K) (b : Fin 4 → K)

def pathV := paramEval liftK (liftK T) (lineLetters (liftK ∘ b) (incl X))
def pathH := paramEval liftK (liftK T * incl X) (lineLetters (liftK ∘ b) (incl X)⁻¹)
def pathD := paramEval liftK (liftK T * incl X) (liftK ∘ b)

theorem triple_variable (i : Fin 5) :
    SurfaceTriple (pathV T b (MvPolynomial.X i)) (pathH T b (MvPolynomial.X i))
      (pathD T b (MvPolynomial.X i)) := by
  unfold pathV pathH pathD
  rw [paramEval_X,paramEval_X,paramEval_X]
  fin_cases i
  · simpa only [mul_one] using (surface_const T).mul (surface_x K)
  · exact surface_const (b 0)
  · exact surface_const (b 1)
  · exact surface_const (b 2)
  · simpa only [mul_one] using (surface_const (b 3)).mul (surface_ratio K)

theorem triple_param (p : ParamRing K) :
    SurfaceTriple (pathV T b p) (pathH T b p) (pathD T b p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    unfold pathV pathH pathD
    rw [paramEval_C,paramEval_C,paramEval_C]
    exact surface_const a
  | add p r hp hr => rw [map_add,map_add,map_add]; exact hp.add hr
  | mul_X p i hp => rw [map_mul,map_mul,map_mul]; exact hp.mul (triple_variable T b i)

theorem surface_unit_pow (K : Type*) [Field K] (n : ℕ) :
    UnitAt ((X : K[X][X])^n) := by simp [UnitAt,vertical]

theorem surface_transfer [NeZero (2 : K)] {a b c : Frac K} {d : K[X][X]}
    (hd : Simple d) (hne : incl (diag d) ≠ 0)
    (hp : SurfaceTriple (a * incl (vertical d)) (b * incl (horizontal d)) (c * incl (diag d)))
    {u v : K} (ha : Regular a u) (hb : Regular b v) :
    Regular c ((u+v)/2) := by
  obtain ⟨n,p,hx,hy,hz⟩ := hp
  have hn := pow_ne_zero n (incl_ne (X_ne_zero (R := K)))
  have he : c * incl (diag (d*X^n)) = incl (diag p) := by
    unfold diag at *
    rw [hz,eval_mul,eval_pow,eval_X,map_mul,map_pow,mul_assoc]
  apply Value.toRegular _ _ he
  · apply (hd.mul_unit (surface_unit_pow K n)).transfer
    · apply ha.toValue
      simpa only [vertical,eval_mul,eval_pow,eval_X,one_pow,mul_one] using hx.symm
    · apply hb.toValue
      unfold horizontal at *
      rw [hy,Polynomial.map_mul,Polynomial.map_pow,map_X,map_mul,map_pow,mul_assoc]
  · have h : incl (diag (d*X^n)) ≠ 0 := by
      unfold diag at *
      rw [eval_mul,eval_pow,eval_X,map_mul,map_pow]
      exact mul_ne_zero hne hn
    exact fun e => h (by rw [e,map_zero])

theorem surface_transfer_unit {a b c : Frac K} {d : K[X][X]}
    (hd : UnitAt d)
    (hp : SurfaceTriple (a * incl (vertical d)) b (c * incl (diag d)))
    {u : K} (ha : Regular a u) : Regular c u := by
  obtain ⟨n,p,hx,_,hz⟩ := hp
  have hu := hd.mul (surface_unit_pow K n)
  have he : c * incl (diag (d*X^n)) = incl (diag p) := by
    unfold diag at *
    rw [hz,eval_mul,eval_pow,eval_X,map_mul,map_pow,mul_assoc]
  apply Value.toRegular _ _ he
  · apply regular_diagonal hu
    apply ha.toValue
    simpa only [vertical,eval_mul,eval_pow,eval_X,one_pow,mul_one] using hx.symm
  · intro h
    apply hu
    rw [← (at_one _).1,h,eval_zero]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Grid Pole Polynomial
noncomputable section

variable {K : Type*} [Field K]

theorem incl_X_regular : Regular (incl (X : K[X])) 1 := by
  simpa using regular_incl (X : K[X])

theorem incl_X_ne : incl (X : K[X]) ≠ 0 :=
  incl_ne Polynomial.X_ne_zero

theorem line_power_outside {D : K} (hD : D ≠ 0) {n : ℕ} (hn : 0 < n) :
    liftK D * (incl (X : K[X]))^n ∉ liftK.fieldRange := by
  intro h
  obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp h
  have hp : (C D) * X^n = C x := by
    apply incl_injective
    change incl (C x) = incl (C D) * (incl X)^n at hx
    rw [← map_pow, ← map_mul] at hx
    exact hx.symm
  have h0 := congrArg (fun p : K[X] => p.eval 0) hp
  have h1 := congrArg (fun p : K[X] => p.eval 1) hp
  have hx0 : x = 0 := by
    simpa [hn.ne'] using h0.symm
  have hDx : D = x := by simpa using h1
  exact hD (hDx.trans hx0)

end
end BCMacdonald.Ward

/-! The two transverse paths have Ω = Ω* X, while the diagonal
has Ω = Ω* X². These are nonconstant even when Ω* is resonant. -/
namespace BCMacdonald.Ward
open Pole Grid Polynomial
noncomputable section

variable {K : Type*} [Field K]

variable (t T : K) (b : Fin 4 → K)

theorem map_tupleOmega {F : Type*} [Field F] (φ : K →+* F) :
    φ (tupleOmega t T b) = tupleOmega (φ t) (φ T) (φ ∘ b) := by
  simp only [tupleOmega_prod,map_div₀,map_pow,map_mul,map_prod,Function.comp_apply]

theorem pathV_omega :
    tupleOmega (liftK t) (liftK T) (lineLetters (liftK ∘ b) (incl X)) =
      liftK (tupleOmega t T b) * incl X := by
  simpa only [mul_one,one_pow,map_tupleOmega t T b liftK] using
    lineOmega (liftK t) (liftK T) (liftK ∘ b) 1 (incl X)

theorem pathH_omega :
    tupleOmega (liftK t) (liftK T * incl X) (lineLetters (liftK ∘ b) (incl X)⁻¹) =
      liftK (tupleOmega t T b) * incl X := by
  rw [lineOmega, ← map_tupleOmega, mul_assoc,sq,mul_assoc,mul_inv_cancel₀ incl_X_ne,mul_one]

theorem pathD_omega :
    tupleOmega (liftK t) (liftK T * incl X) (liftK ∘ b) =
      liftK (tupleOmega t T b) * (incl X)^2 := by
  simpa only [lineLetters_one,mul_one,map_tupleOmega t T b liftK] using
    lineOmega (liftK t) (liftK T) (liftK ∘ b) (incl X) 1

variable {t T b}

theorem pathV_outside (ho : tupleOmega t T b ≠ 0) :
    tupleOmega (liftK t) (liftK T) (lineLetters (liftK ∘ b) (incl X)) ∉ liftK.fieldRange := by
  rw [pathV_omega]
  simpa only [pow_one] using line_power_outside ho one_pos

theorem pathH_outside (ho : tupleOmega t T b ≠ 0) :
    tupleOmega (liftK t) (liftK T * incl X) (lineLetters (liftK ∘ b) (incl X)⁻¹) ∉
      liftK.fieldRange := by
  rw [pathH_omega]
  simpa only [pow_one] using line_power_outside ho one_pos

theorem pathD_outside (ho : tupleOmega t T b ≠ 0) :
    tupleOmega (liftK t) (liftK T * incl X) (liftK ∘ b) ∉ liftK.fieldRange := by
  rw [pathD_omega]
  exact line_power_outside ho (by decide : 0 < 2)

end
end BCMacdonald.Ward

/-! The three normalized solutions live in the same one-variable
field, using three different assignments of the original parameters. -/
namespace BCMacdonald.Ward
open Pole Grid Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {q t T s : K} {b : Fin 4 → K}

structure LineSystem (q t T : K) (b : Fin 4 → K) : Prop where
  independent : AlgebraicIndependent ℚ ![q,t]
  square : ∃ s, s^2 = q
  outside : tupleOmega t T b ≠ 0

set_option maxHeartbeats 850000 in
theorem line_rows (ha : AlgebraicIndependent ℚ ![q,t]) (hs : ∃ s, s^2 = q)
    {U : Frac K} {c : Fin 4 → Frac K} (ho : tupleOmega (liftK t) U c ∉ liftK.fieldRange) :
    HasRows (liftK q) (liftK t) U c :=
  lifted_rows (E := Frac K) (T := U) (c := c) liftK hs.choose_spec ha ho

namespace LineSystem
variable (A : LineSystem q t T b)
include A

theorem rowsV : HasRows (liftK q) (liftK t) (liftK T) (lineLetters (liftK ∘ b) (incl X)) :=
  line_rows A.independent A.square (pathV_outside A.outside)

theorem rowsH : HasRows (liftK q) (liftK t) (liftK T * incl X)
    (lineLetters (liftK ∘ b) (incl X)⁻¹) :=
  line_rows A.independent A.square (pathH_outside A.outside)

theorem rowsD : HasRows (liftK q) (liftK t) (liftK T * incl X) (liftK ∘ b) :=
  line_rows A.independent A.square (pathD_outside A.outside)

def valV (f : MvPolynomial ℕ K) := rowsAt A.rowsV (MvPolynomial.map liftK f)
def valH (f : MvPolynomial ℕ K) := rowsAt A.rowsH (MvPolynomial.map liftK f)
def valD (f : MvPolynomial ℕ K) := rowsAt A.rowsD (MvPolynomial.map liftK f)

theorem common (i : ColShape) (x : ℕ → K) :
    let f := translateP x (monicP A.independent i)
    let d := paramDen q t i
    SurfaceTriple (A.valV f * pathV T b d) (A.valH f * pathH T b d) (A.valD f * pathD T b d) := by
  intro f d
  obtain ⟨p,hp⟩ := uniform_numerator A.square.choose_spec A.independent i x
  have hv : A.valV f * pathV T b d = pathV T b p :=
    hp liftK _ _ (pathV_outside A.outside) A.rowsV
  have hh : A.valH f * pathH T b d = pathH T b p :=
    hp liftK _ _ (pathH_outside A.outside) A.rowsH
  have hd : A.valD f * pathD T b d = pathD T b p :=
    hp liftK _ _ (pathD_outside A.outside) A.rowsD
  rw [hv,hh,hd]
  exact triple_param T b p

theorem pathD_ne (i : ColShape) :
    pathD T b (paramDen q t i) ≠ 0 :=
  paramDen_ne (q := q) (t := t) liftK (A.independent.ne_zero 0) (A.independent.ne_zero 1)
    (pathD_outside A.outside) i

end LineSystem
end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Pole Grid Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {q t T s : K} {b : Fin 4 → K}

theorem rank_path_map (hs : s^2 = q) (hb : ∀ i, b i ≠ 0) (A : LineSystem q t T b)
    (x : ℕ → K) (i : ColShape) (φ : RatFunc K →+* Frac K)
    (hc : ∀ a, φ (RatFunc.C a) = liftK a) (hx : φ RatFunc.X = liftK T * incl X) :
    φ (rankMoment hs A.independent hb x i) =
      A.valD (translateP x (monicP A.independent i)) := by
  obtain ⟨p,hp⟩ := uniform_numerator hs A.independent i x
  have ht : t ≠ 0 := A.independent.ne_zero 1
  have hq : q ≠ 0 := A.independent.ne_zero 0
  have hu : ∀ j, φ (rankLetters b j) = (liftK ∘ b) j := fun j => hc _
  exact hp.map hq ht φ hc hx hu (rankOmega_ne ht hb) (pathD_outside A.outside)
    (rank_hasRows hs A.independent hb) A.rowsD

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Pole Grid Polynomial
noncomputable section

variable {K : Type*} [Field K]

def rankScale {T : K} (hT : T ≠ 0) : RatFunc K →+* Frac K := by
  letI : Invertible T := invertibleOfNonzero hT
  let e : K[X] ≃ₐ[K] K[X] := Polynomial.algEquivCMulXAddC T 0
  let φ : K[X] →+* Frac K := incl.comp e.toRingHom
  exact RatFunc.liftRingHom φ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (incl_injective.comp e.injective))

theorem rankScale_C {T : K} (hT : T ≠ 0) (a : K) :
    rankScale hT (RatFunc.C a) = Grid.liftK a := by
  letI : Invertible T := invertibleOfNonzero hT
  rw [← RatFunc.algebraMap_C, ← RatFunc.ofFractionRing_algebraMap]
  simp [rankScale, Grid.liftK]

theorem rankScale_X {T : K} (hT : T ≠ 0) :
    rankScale hT RatFunc.X = Grid.liftK T * incl X := by
  letI : Invertible T := invertibleOfNonzero hT
  rw [← RatFunc.algebraMap_X, ← RatFunc.ofFractionRing_algebraMap]
  simp [rankScale, Grid.liftK, Polynomial.algEquivCMulXAddC]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Pole Grid Polynomial
noncomputable section

variable {K : Type*} [Field K] {T : K}

theorem rank_regular_num (φ : RatFunc K →+* Frac K)
    (hc : ∀ a, φ (RatFunc.C a) = liftK a)
    (hx : φ RatFunc.X = liftK T * incl X)
    {M : RatFunc K} {v : K} (h : Regular (φ M) v) :
    M.denom.eval T ≠ 0 ∧ M.num.eval T = v * M.denom.eval T := by
  have hpoly (p : K[X]) : Regular (φ (algebraMap K[X] (RatFunc K) p)) (p.eval T) := by
    have hp : ∀ p : K[X], Regular (φ (algebraMap K[X] (RatFunc K) p)) (p.eval T) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          simpa [map_add, eval_add] using hp.add hq
      | monomial n a =>
          have hC : Regular (φ (RatFunc.C a)) a := by
            rw [hc]
            simpa [Grid.liftK] using (regular_incl (C a))
          have hX : Regular (φ RatFunc.X) T := by
            rw [hx]
            simpa [Grid.liftK] using (regular_incl (C T)).mul (regular_incl X)
          have hpow : Regular ((φ RatFunc.X)^n) (T^n) := by
            induction n with
            | zero => simpa using (regular_incl (1 : K[X]))
            | succ n ih => simpa [pow_succ] using ih.mul hX
          simpa [map_mul, map_pow, eval_monomial] using hC.mul hpow
    exact hp p
  have hden := hpoly M.denom
  have hnum := hpoly M.num
  have hrepr : M * algebraMap K[X] (RatFunc K) M.denom = algebraMap K[X] (RatFunc K) M.num := by
    have hr := RatFunc.num_div_denom M
    have hd : algebraMap K[X] (RatFunc K) M.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero M)
    apply (div_eq_iff hd).mp at hr
    exact hr.symm
  have hmap : φ M * φ (algebraMap K[X] (RatFunc K) M.denom) =
      φ (algebraMap K[X] (RatFunc K) M.num) := by
    simpa only [map_mul] using congrArg φ hrepr
  have hv : M.num.eval T = v * M.denom.eval T := by
    apply Regular.unique hnum
    rw [← hmap]
    exact h.mul hden
  have hcop := RatFunc.isCoprime_num_denom M
  have hnotboth : M.num.eval T ≠ 0 ∨ M.denom.eval T ≠ 0 := by
    simpa only [aeval_def] using (aeval_ne_zero_of_isCoprime hcop T)
  have hdenne : M.denom.eval T ≠ 0 := by
    intro hd
    have hn : M.num.eval T = 0 := by rw [hv, hd, mul_zero]
    rcases hnotboth with hnum | hden
    · exact hnum hn
    · exact hden hd
  exact ⟨hdenne, hv⟩

end
end BCMacdonald.Ward

/-! Regularity for arbitrary ground polynomials on a fixed flipped rank.
The shift need not be constant as the boundary parameters vary. -/
namespace BCMacdonald.Ward
open Pole Grid MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {h m I J : ℕ} {q t : K}
    {b : Fin 4 → Frac K} {b₀ : Fin 4 → K} {S : Finset (Fin 4)} {s U : K} {T : Frac K}

set_option maxHeartbeats 850000 in
theorem mixed_flip_regular (hs : s^2 = q) (ha : AlgebraicIndependent ℚ ![q,t])
    (hI : h ≤ I) (hJ : m ≤ J) (hb : ∀ i, Regular (b i) (b₀ i)) (hn : ∀ i, b₀ i ≠ 0)
    (hT : Regular T U) (he : Even S.card)
    (hr : flipRank (liftK t) T b S = (liftK t)^h*((liftK q)⁻¹)^m)
    (hΩ : tupleOmega t U b₀ = (q^J)⁻¹*t^I)
    (ho : tupleOmega (liftK t) T b ∉ liftK.fieldRange)
    (H : HasRows (liftK q) (liftK t) T b) (f : MvPolynomial ℕ K) :
    ∃ c, Regular (rowsAt H (MvPolynomial.map liftK f)) c := by
  have ha' := independent_field_map liftK ha
  have ht : t ≠ 0 := ha.ne_zero 1
  have ht' : liftK t ≠ 0 := ha'.ne_zero 1
  have hn' : ∀ j, b j ≠ 0 := fun j => (hb j).ne_zero (hn j)
  have hv := tupleOmega_regular ht hT hb
  rw [← flipOmega ht' hn' T he] at ho hv
  have H' := line_rows ha ⟨s,hs⟩ ho
  have hf := even_flip ht' (trans_units (ha'.transcendental 1)) hn' he
    (rowsAt_unique H) (rowsAt_spec H')
  rw [hf]
  have hL := rowsAt_spec H'
  generalize rowsAt H' = M at hL ⊢
  rw [hr] at ho hv hL
  rw [hΩ] at hv
  suffices M (translateP (flipShift (liftK t) b S) (MvPolynomial.map liftK f)) ∈
      mixRegSpace K false by
    obtain ⟨c,hc,_⟩ := this
    exact ⟨c,hc⟩
  apply mix_resonant_eval ha hI hJ (flipLetters_regular t hb hn S) ho hv hL
  intro x y _ _
  rw [eval_translateP]
  exact ⟨eval (mixPaired q t x y + flipShift t b₀ S) f,
    regular_mapped_eval f (fun k => (mix_regular_base _).add
      (flipShift_regular (trans_units (ha.transcendental 1)) hb hn S k)), by simp⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {K F : Type*} [Field K] [Field F]

theorem map_flipRank (φ : K →+* F) (t T : K) (b : Fin 4 → K) (S : Finset (Fin 4)) :
    φ (flipRank t T b S) = flipRank (φ t) (φ T) (φ ∘ b) S := by
  simp [flipRank, map_div₀, map_prod, Function.comp_apply]

theorem map_flipShift (φ : K →+* F) (t : K) (b : Fin 4 → K) (S : Finset (Fin 4)) :
    φ ∘ flipShift t b S = flipShift (φ t) (φ ∘ b) S := by
  funext k
  simp [flipShift, map_sum, map_sub, map_div₀, map_pow, Function.comp_apply]

theorem map_mixAlphabet {h m : ℕ} (φ : K →+* F) (q t : K)
    (u : Fin h → K) (v : Fin m → K) :
    φ ∘ mixAlphabet q t u v = mixAlphabet (φ q) (φ t) (φ ∘ u) (φ ∘ v) := by
  funext j
  simp [mixAlphabet, map_sub, map_sum, map_div₀, map_pow, Function.comp_apply]

theorem lineShift_fixed_off (t : F) (b : Fin 4 → F) (z : F)
    {S : Finset (Fin 4)} (h3 : 3 ∉ S) :
    flipShift t (lineLetters b z) S = flipShift t b S := by
  funext k
  unfold flipShift
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ 3 := ne_of_mem_of_not_mem hi h3
  simp [lineLetters, hne]

end
end BCMacdonald.Ward

/-! On the first path the flip avoids the moving boundary parameter.
The alphabet is constant there, so generic descent gives an identity on
the entire path, including the cases with no resonant box. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t T s : F} {b : Fin 4 → F}
    {h m r l : ℕ} {S : Finset (Fin 4)} {K : Subfield F}

theorem mixed_flip_generic_zero (hs : s^2 = q) (ha : AlgebraicIndependent ℚ ![q,t])
    (hqK : q ∈ K) (htK : t ∈ K) (ho : tupleOmega t T b ∉ K) (hn : ∀ i, b i ≠ 0)
    (he : Even S.card) (hr : flipRank t T b S = t^h*(q⁻¹)^m)
    (H : HasRows q t T b) {u : Fin r → F} {v : Fin l → F} (x : ℕ → F)
    (hx : flipShift t b S + x = mixAlphabet q t u v)
    (i : ColShape) (hout : m+m+l < i.row (h+h+r)) :
    rowsAt H (translateP x (monicP ha i)) = 0 := by
  obtain ⟨H',hf⟩ := rowsAt_flip hs ha hqK htK ho hn he H
  rw [hf,translateP_add,hx]
  have hL := rowsAt_spec H'
  generalize rowsAt H' = M at hL ⊢
  rw [← flipOmega (show t ≠ 0 from ha.ne_zero 1) hn T he] at ho
  rw [hr] at ho hL
  apply mixed_rank_descent ha hqK htK h m ho hL
  intro a d _ _
  rw [eval_translateP]
  exact mixPaired_shift_zero ha i hout a d u v

end
end BCMacdonald.Ward
