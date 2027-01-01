import Proof.OperatorDegree

/-! The four independent strings in Lemma 3. The shifted pair is
invariant separately for every length and every initial letter. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

section Strings
variable {R : Type*} [CommRing R]

def qString (q x : R) (k : ℕ) := ∏ j ∈ range k, (1-x*q^j)

theorem qString_slide (q x : R) (k : ℕ) :
    qString q (q*x) k * (1-x) = qString q x k * (1-x*q^k) := by
  induction k with
  | zero => simp [qString]
  | succ k ih =>
    rw [qString, prod_range_succ, mul_right_comm, ← qString, ih,
      show q*x*q^k = x*q^(k+1) by ring, qString, qString, prod_range_succ]

def rawString (q c a b : R) (k : ℕ) := qString q (c*a) k * qString q (c*b) k

def movedString (q c a b : R) (k : ℕ) := qString q (c*a) k * qString q (c*(q*b)) k

theorem movedString_clear (q c a b : R) (k : ℕ) :
    movedString q c a b k * (1-c*b) = rawString q c a b k * (1-c*q^k*b) := by
  rw [movedString, rawString, mul_assoc, mul_left_comm c q b, qString_slide,
    mul_right_comm c b (q^k), ← mul_assoc]

theorem movedString_swap (q c a b r : R) (k : ℕ) (h : q*r = 1) :
    movedString q c (q*b) (r*a) k = movedString q c a b k := by
  rw [movedString, movedString, ← mul_assoc q r, h, one_mul, mul_comm]

def fourSeeds (s : R) : Fin 4 → R := ![1,-1,s,-s]

def rawFour (q s a b : R) (k : Fin 4 → ℕ) :=
  ∏ i, rawString q (fourSeeds s i) a b (k i)

def movedFour (q s a b : R) (k : Fin 4 → ℕ) :=
  ∏ i, movedString q (fourSeeds s i) a b (k i)

theorem fourSeeds_prod (s b : R) :
    (∏ i : Fin 4, (1-fourSeeds s i*b)) = (1-b^2)*(1-s^2*b^2) := by
  simp [Fin.prod_univ_four, fourSeeds]
  ring

theorem movedFour_clear {q s : R} (hq : s^2 = q) (a b : R) (k : Fin 4 → ℕ) :
    movedFour q s a b k * ((1-b^2)*(1-q*b^2)) =
      rawFour q s a b k * ∏ i, (1-fourSeeds s i*q^(k i)*b) := by
  rw [← hq, ← fourSeeds_prod, movedFour, rawFour, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => movedString_clear _ _ _ _ _

theorem movedFour_swap (q s a b r : R) (k : Fin 4 → ℕ) (h : q*r = 1) :
    movedFour q s (q*b) (r*a) k = movedFour q s a b k :=
  prod_congr rfl fun _ _ => movedString_swap _ _ _ _ _ _ h

end Strings
end
end BCMacdonald.Ward

/-! Cancel the opposite letter and shift the remaining cross strings
and the four boundary strings. The q-pole is cancelled algebraically. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F]

theorem movedString_ratio (q c x : F) (m : ℕ) (hx : x ≠ 0) (hc : x ≠ c) :
    rawString q c x x⁻¹ m * ((x-q^m*c)/(x-c)) = movedString q c x x⁻¹ m := by
  have he := movedString_clear q c x x⁻¹ m
  have hm := congrArg (fun z => z*x) he
  simp only [mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ hx, mul_one] at hm
  rw [← mul_div_assoc, div_eq_iff (sub_ne_zero.mpr hc), mul_comm (q^m) c]
  exact hm.symm

def endLetters (q s : F) (k : Fin 4 → ℕ) (i : Fin 4) := fourSeeds s i * q^(k i)

def fourAt (b : Fin 4 → F) (x : F) := fourNumer (b 0) (b 1) (b 2) (b 3) x

theorem fourAt_prod (b : Fin 4 → F) (x : F) :
    fourAt b x = ∏ i, (1-b i*x⁻¹) := by
  simp [fourAt, fourNumer, Fin.prod_univ_four, div_eq_mul_inv]

theorem rawFour_shift {q s : F} (hs : s^2 = q) (k : Fin 4 → ℕ) (x : F) :
    rawFour q s x x⁻¹ k * fourAt (endLetters q s k) x =
      movedFour q s x x⁻¹ k * ((1-x⁻¹^2)*(1-q/x^2)) := by
  rw [fourAt_prod]
  unfold endLetters
  rw [← movedFour_clear hs, inv_pow, div_eq_mul_inv]

variable [Fintype κ] [DecidableEq κ]

def crossWeight (a : κ × Bool → F) (t : F) (i : κ × Bool) :=
  ∏ j ∈ univ.erase i.1, ∏ c : Bool, (a i-t*a (j,c))/(a i-a (j,c))

variable {a : κ × Bool → F} {t : F}

theorem clearOpposite (L : PairData a t) (i : κ × Bool) :
    (1-(a i)⁻¹^2) * (a i)^2 / ((a i)^2-t) * weight univ a t i = crossWeight a t i := by
  have hx := pair_ne_zero a L.pair i
  have hp := prod_flip a L.pair i
  have hd : a i - a (i.1,!i.2) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh := L.inj he
    rcases i with ⟨i,b⟩
    cases b <;> simp at hh
  have ht := sub_ne_zero.mpr (L.edge i)
  rw [weight_pair a t i.1 i.2, ← mul_assoc, crossWeight]
  suffices (1-(a i)⁻¹^2)*(a i)^2/((a i)^2-t) *
      ((a i-t*a (i.1,!i.2))/(a i-a (i.1,!i.2))) = 1 by rw [this, one_mul]
  rw [eq_inv_of_mul_eq_one_right hp] at hd ⊢
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero ht hd), one_mul]
  field_simp

end
end BCMacdonald.Ward

/-! Local part of the finite weight touching one coordinate. After
the shifts it is invariant under the twist of that coordinate and
inversion of all remaining pairs. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ]

def rawIncident (a : κ × Bool → F) (q s : F) (m : ℕ) (k : Fin 4 → ℕ) (i : κ × Bool) :=
  rawFour q s (a i) (a i)⁻¹ k *
    ∏ j ∈ univ.erase i.1, ∏ c : Bool, rawString q (a (j,c)) (a i) (a i)⁻¹ m

def movedIncident (a : κ × Bool → F) (q s : F) (m : ℕ) (k : Fin 4 → ℕ) (i : κ × Bool) :=
  movedFour q s (a i) (a i)⁻¹ k *
    ∏ j ∈ univ.erase i.1, ∏ c : Bool, movedString q (a (j,c)) (a i) (a i)⁻¹ m

variable {q s : F} {a : κ × Bool → F} {m : ℕ}

theorem incident_clear (L : PairData a (q^m)) (hs : s^2 = q) (k : Fin 4 → ℕ) (i : κ × Bool) :
    rawIncident a q s m k i * fourAt (endLetters q s k) (a i) * crossWeight a (q^m) i =
      movedIncident a q s m k i * ((1-(a i)⁻¹^2)*(1-q/(a i)^2)) := by
  rw [rawIncident, mul_right_comm (rawFour _ _ _ _ _), rawFour_shift hs, movedIncident, crossWeight,
    mul_assoc (movedFour _ _ _ _ _ * _), mul_right_comm (movedFour _ _ _ _ _) _
      ((1-(a i)⁻¹^2)*(1-q/(a i)^2)), ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun b _ => movedString_ratio _ _ _ _ (pair_ne_zero a L.pair i) ?_
  exact fun h => (mem_erase.mp hj).1 (congrArg Prod.fst (L.inj h.symm))

theorem incident_row (L : PairData a (q^m)) (hs : s^2 = q) (k : Fin 4 → ℕ)
    (i : κ × Bool) (r : ℕ) (z : F) :
    rawIncident a q s m k i *
      (fourAt (endLetters q s k) (a i) * cancelPower q (a i) r * z *
        (a i)^2 / ((a i)^2-q^m) * weight univ a (q^m) i) =
    movedIncident a q s m k i * ((a i)^r-(q*(a i)⁻¹)^r) * z := by
  have he := incident_clear L hs k i
  rw [← clearOpposite L i] at he
  have hne : 1-(a i)⁻¹^2 ≠ 0 := by
    have H := prod_flip a L.pair i
    have h : (a i)⁻¹ ≠ a i := by
      rw [← eq_inv_of_mul_eq_one_right H]
      intro heq
      have hh := L.inj heq
      rcases i with ⟨i,b⟩
      cases b <;> simp at hh
    intro heq
    have hx := pair_ne_zero a L.pair i
    apply h
    apply mul_right_cancel₀ (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx, ← pow_two]
    exact (sub_eq_zero.mp heq).symm
  apply mul_left_cancel₀ hne
  rw [← cancelPower_eq q (a i) (pair_ne_zero a L.pair i) r]
  simp only [div_eq_mul_inv] at he ⊢
  linear_combination (cancelPower q (a i) r * z) * he

end
end BCMacdonald.Ward

/-! Express a scalar Ward test times the finite weight as the sum of
shifted antisymmetric terms. The remaining product away from the
chosen coordinate is allowed to depend on that coordinate's index. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F E κ : Type*} [Field F] [Field E]

theorem map_endLetters (φ : F →+* E) (q s : F) (k : Fin 4 → ℕ) (i : Fin 4) :
    φ (endLetters q s k i) = endLetters (φ q) (φ s) k i := by
  have he : φ (fourSeeds s i) = fourSeeds (φ s) i := by
    fin_cases i <;> simp [fourSeeds]
  rw [endLetters, endLetters, map_mul, he, map_pow]

variable [CharZero F] [CharZero E] [Fintype κ] [DecidableEq κ]

theorem string_reduction (φ : F →+* E) {q s : F} (hs : s^2 = q) {m : ℕ}
    (ht : q^m ≠ 0) (h1 : q^m ≠ 1) (k : Fin 4 → ℕ)
    {a : κ × Bool → E} (L : PairData a (φ q ^ m))
    (W : E) (rest : κ × Bool → E)
    (hW : ∀ i, W = rest i * rawIncident a (φ q) (φ s) m k i)
    (r : ℕ) (f : MvPolynomial ℕ F) :
    W * eval (fun j => ps a (j+1)) (MvPolynomial.map φ
      (polynomialRow q (q^m) ((q^m) ^ Fintype.card κ) (lettersFour (endLetters q s k)) r f)) =
      (1-φ (q^m)) * ∑ i, rest i * (movedIncident a (φ q) (φ s) m k i *
        ((a i)^r-(φ q*(a i)⁻¹)^r) * deletedTest a (MvPolynomial.map φ f) i) := by
  have hL : PairData a (φ (q^m)) := by rwa [map_pow]
  have hs' : φ s ^ 2 = φ q := by rw [← map_pow, hs]
  rw [scalar_row_finite φ ht h1 hL, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hW i, mul_assoc]
  simp only [map_endLetters, map_pow]
  exact congrArg (rest i * ·) (incident_row L hs' k i r (deletedTest a (MvPolynomial.map φ f) i))

end
end BCMacdonald.Ward

/-! Local twist symmetry of the shifted four-string weight and of
the arbitrary deleted-pair multiplier. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ]
    {q : F} {a b : κ × Bool → F} {i : κ × Bool}

def TwistedLetters (q : F) (i : κ × Bool) (a b : κ × Bool → F) : Prop :=
  b i = q*(a i)⁻¹ ∧ ∀ j, j ≠ i.1 → ∀ c : Bool, b (j,c) = a (j,!c)

theorem TwistedLetters.moved (h : TwistedLetters q i a b) (hq : q ≠ 0)
    (s : F) (m : ℕ) (k : Fin 4 → ℕ) :
    movedIncident b q s m k i = movedIncident a q s m k i := by
  have he : (b i)⁻¹ = q⁻¹*a i := by rw [h.1, mul_inv, inv_inv]
  rw [movedIncident, movedIncident, he, h.1, movedFour_swap _ _ _ _ _ _ (mul_inv_cancel₀ hq)]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp only [Fintype.prod_bool, h.2 j (mem_erase.mp hj).1, Bool.not_true, Bool.not_false,
    movedString_swap _ _ _ _ _ _ (mul_inv_cancel₀ hq)]
  rw [mul_comm]

theorem TwistedLetters.deleted (h : TwistedLetters q i a b)
    (ha : ∀ j, a (j,true) * a (j,false) = 1)
    (hb : ∀ j, b (j,true) * b (j,false) = 1)
    (f : MvPolynomial ℕ F) :
    deletedTest b f i = deletedTest a f i := by
  rw [deletedTest, deletedTest, pairPowers_erase b hb, pairPowers_erase a ha]
  apply congrArg (fun p : ℕ → F => eval p f)
  funext n
  unfold pairPowers
  refine sum_congr rfl fun j hj => ?_
  simp only [h.2 j (mem_erase.mp hj).1, Bool.not_true, Bool.not_false]
  ring

end
end BCMacdonald.Ward

/-! A finite sample follows from a nonzero constant term and local
twist differences. Only the displayed Laurent expressions are tested.
A linear extension of coefficient extraction suffices on the field. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F] [CharZero E]
  {q s : F} {m n : ℕ}

def weightedSample (C : E →ₗ[F] F) (W : E) (a : Fin n × Bool → E) :
    MvPolynomial ℕ F →ₗ[F] F :=
  C.comp ((LinearMap.mulLeft F W).comp
    (aeval (R := F) (fun j => ps a (j+1))).toLinearMap)

omit [CharZero F] [CharZero E] in
theorem weightedSample_one (C : E →ₗ[F] F) (W : E) (a : Fin n × Bool → E) :
    weightedSample C W a 1 = C W := by
  change C (W * aeval (R := F) (fun j => ps a (j+1)) 1) = C W
  rw [map_one, mul_one]

theorem weightedSample_test (hs : s^2 = q) (ht : q^m ≠ 0) (h1 : q^m ≠ 1)
    (k : Fin 4 → ℕ) {a : Fin n × Bool → E} (L : PairData a (algebraMap F E q ^ m))
    (W : E) (rest : Fin n × Bool → E)
    (hW : ∀ i, W = rest i * rawIncident a (algebraMap F E q) (algebraMap F E s) m k i)
    (C : E →ₗ[F] F) (r : ℕ) (f : MvPolynomial ℕ F)
    (hz : ∀ i, C (rest i * (movedIncident a (algebraMap F E q) (algebraMap F E s) m k i *
      ((a i)^r-(algebraMap F E q*(a i)⁻¹)^r) * deletedTest a (MvPolynomial.map (algebraMap F E) f) i)) = 0) :
    weightedSample C W a (polynomialRow q (q^m) ((q^m)^n) (lettersFour (endLetters q s k)) r f) = 0 := by
  have he := string_reduction (algebraMap F E) hs ht h1 k L W rest hW r f
  rw [Fintype.card_fin] at he
  change C (W * aeval (R := F) (fun j => ps a (j+1))
    (polynomialRow q (q^m) ((q^m)^n) (lettersFour (endLetters q s k)) r f)) = 0
  rw [aeval_def, eval₂_eq_eval_map, he, ← map_one (algebraMap F E), ← map_sub,
    ← Algebra.smul_def, map_smul, map_sum]
  simp only [hz, sum_const_zero, smul_zero]

/- The factor left over after removing the incident strings is
unchanged. The entire local expression then changes sign. -/
omit [CharZero F] in
theorem TwistedLetters.antisymmetric {a b : Fin n × Bool → F} {i : Fin n × Bool}
    (h : TwistedLetters q i a b) (hq : q ≠ 0)
    (ha : ∀ j, a (j,true) * a (j,false) = 1)
    (hb : ∀ j, b (j,true) * b (j,false) = 1)
    (s : F) (m : ℕ) (k : Fin 4 → ℕ) (r : ℕ) (f : MvPolynomial ℕ F) :
    movedIncident b q s m k i * ((b i)^r-(q*(b i)⁻¹)^r) * deletedTest b f i =
      -(movedIncident a q s m k i * ((a i)^r-(q*(a i)⁻¹)^r) * deletedTest a f i) := by
  have he : q*(b i)⁻¹ = a i := by
    rw [h.1, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  rw [h.moved hq, h.deleted ha hb, he, h.1]
  ring

end
end BCMacdonald.Ward
