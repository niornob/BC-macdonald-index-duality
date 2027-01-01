import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Algebraic.Basic
import Proof.BoundaryShifts
import Proof.Resonance

/-! A torus over scalar coefficients. We embed only to apply the
finite Ward formula. All constant terms are read on Laurent inputs. -/
namespace BCMacdonald.Ward
open SD3
noncomputable section

abbrev Grid (F : Type*) [CommRing F] (n : ℕ) := AddMonoidAlgebra F (Weight n)

variable {F : Type*} [Field F] {n : ℕ}

abbrev GridField (F : Type*) [Field F] (n : ℕ) := FractionRing (Grid F n)

def gridX (F : Type*) [CommRing F] (n : ℕ) (i : Fin n × Bool) : Grid F n :=
  AddMonoidAlgebra.single (signedUnit i.1 i.2) 1

abbrev gridEmb : Grid F n →+* GridField F n := algebraMap _ _

theorem gridEmb_inj : Function.Injective (gridEmb (F := F) (n := n)) :=
  IsFractionRing.injective _ _

theorem gridEmb_scalar (x : F) :
    gridEmb (algebraMap F (Grid F n) x) = algebraMap F (GridField F n) x :=
  (IsScalarTower.algebraMap_apply F (Grid F n) (GridField F n) x).symm

def gridPoints (F : Type*) [Field F] (n : ℕ) (i : Fin n × Bool) : GridField F n :=
  gridEmb (gridX F n i)

theorem signed_flip (i : Fin n) (b : Bool) :
    signedUnit i (!b) = -signedUnit i b := by
  funext k
  cases b <;> by_cases h : k = i <;> simp [signedUnit, h]

theorem gridX_pair (i : Fin n) : gridX F n (i,true) * gridX F n (i,false) = 1 := by
  have he : signedUnit i true + signedUnit i false = 0 := by
    rw [show signedUnit i false = -signedUnit i true from signed_flip i true, add_neg_cancel]
  rw [gridX, gridX, AddMonoidAlgebra.single_mul_single]
  simp only [he, one_mul]
  rfl

theorem gridPoints_pair (i : Fin n) :
    gridPoints F n (i,true) * gridPoints F n (i,false) = 1 := by
  rw [gridPoints, gridPoints, ← map_mul, gridX_pair, map_one]

theorem gridPoints_inj : Function.Injective (gridPoints F n) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have he := gridEmb_inj h
  have hu : signedUnit i b = signedUnit j c := by
    by_contra hn
    have hh := congrArg (fun p : Grid F n => p (signedUnit i b)) he
    simp [gridX, hn] at hh
  have hh := congrFun hu i
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp_all [signedUnit]
  · cases b <;> simp [signedUnit,hij] at hh

theorem gridPoints_sq (i : Fin n × Bool) (t : F) :
    gridPoints F n i ^ 2 ≠ algebraMap F (GridField F n) t := by
  intro h
  rw [gridPoints, pow_two, ← map_mul, ← gridEmb_scalar] at h
  have he := gridEmb_inj h
  let w := signedUnit i.1 i.2
  have hn : w + w ≠ 0 := by
    intro hz
    have hh := congrFun hz i.1
    rcases i with ⟨i,b⟩
    cases b <;> simp [w,signedUnit] at hh
  change AddMonoidAlgebra.single w (1:F) * AddMonoidAlgebra.single w 1 =
    AddMonoidAlgebra.single (0:Weight n) t at he
  rw [AddMonoidAlgebra.single_mul_single] at he
  have hh := congrArg (fun p : Grid F n => p (w+w)) he
  simp [hn] at hh

theorem gridPairData (hn : 0 < n) {t : F} (ht : t ≠ 0) (h1 : t ≠ 1) :
    PairData (gridPoints F n) (algebraMap F (GridField F n) t) where
  pos := by simpa
  inj := gridPoints_inj
  pair := gridPoints_pair
  t0 := by simpa
  t1 := by simpa
  edge := fun i => gridPoints_sq i t

theorem gridCT_exists (F : Type*) [Field F] (n : ℕ) :
    ∃ C : GridField F n →ₗ[F] F, ∀ p : Grid F n, C (gridEmb p) = p 0 := by
  let L : Grid F n →ₗ[F] GridField F n := (IsScalarTower.toAlgHom F (Grid F n) (GridField F n)).toLinearMap
  have hi : Function.Injective L := gridEmb_inj
  obtain ⟨g,hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let c : Grid F n →ₗ[F] F := Finsupp.lapply 0
  refine ⟨c.comp g, fun p => ?_⟩
  change c ((g.comp L) p) = _
  rw [hg]
  rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3 SD3.Graded AddMonoidAlgebra
noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

private def gridCharacter {q : F} (hq : q ≠ 0) (i : Fin n × Bool) :
    Multiplicative (Weight n) →* AddMonoidAlgebra F (Weight n) where
  toFun x := single (-x.toAdd) (q ^ dir i x.toAdd)
  map_one' := by
    change single (0 : Weight n) (q ^ dir i 0) = 1
    ext w
    by_cases hw : w = 0
    · subst w
      simp [dir, one_def]
    · simp [hw, one_def]
  map_mul' x y := by
    change single (-(x.toAdd + y.toAdd)) (q ^ dir i (x.toAdd+y.toAdd)) =
      single (-x.toAdd) (q ^ dir i x.toAdd) * single (-y.toAdd) (q ^ dir i y.toAdd)
    rw [single_mul_single]
    simp [map_add, zpow_add₀ hq, add_comm]

def gridTwist {q : F} (hq : q ≠ 0) (i : Fin n × Bool) :
    AddMonoidAlgebra F (Weight n) →ₐ[F] AddMonoidAlgebra F (Weight n) :=
  AddMonoidAlgebra.lift F (AddMonoidAlgebra F (Weight n)) (Weight n) (gridCharacter hq i)

theorem gridTwist_single {q : F} (hq : q ≠ 0) (i : Fin n × Bool)
    (w : Weight n) (c : F) :
    gridTwist hq i (single w c) = single (-w) (c*q^(dir i w)) := by
  rw [gridTwist, AddMonoidAlgebra.lift_single]
  simp [gridCharacter, smul_eq_mul]

theorem gridTwist_ct {q : F} (hq : q ≠ 0) (i : Fin n × Bool)
    (f : AddMonoidAlgebra F (Weight n)) : (gridTwist hq i f) 0 = f 0 := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp [gridTwist]
  | add f g hf hg => simp [map_add, hf, hg]
  | single w c =>
      rw [gridTwist_single]
      by_cases hw : w = 0
      · subst w
        simp [dir]
      · simp [hw]

end
end BCMacdonald.Ward

/-! The two embeddings of the Laurent torus related by the single
coordinate twist agree on the coefficient field. -/
namespace BCMacdonald.Ward
open SD3
noncomputable section

variable {F : Type*} [Field F] {n : ℕ} {q : F}

def twistedEmb (hq : q ≠ 0) (i : Fin n × Bool) : Grid F n →+* GridField F n :=
  gridEmb.comp (gridTwist hq i).toRingHom

theorem gridEmb_comp (F : Type*) [Field F] (n : ℕ) :
    gridEmb.comp (algebraMap F (Grid F n)) = algebraMap F (GridField F n) :=
  RingHom.ext fun x => gridEmb_scalar x

theorem twistedEmb_comp (hq : q ≠ 0) (i : Fin n × Bool) :
    (twistedEmb hq i).comp (algebraMap F (Grid F n)) = algebraMap F (GridField F n) := by
  ext x
  change gridEmb (gridTwist hq i (algebraMap F (Grid F n) x)) = _
  rw [AlgHom.commutes, gridEmb_scalar]

theorem gridTwist_self (hq : q ≠ 0) (i : Fin n × Bool) :
    gridTwist hq i (gridX F n i) =
      algebraMap F (Grid F n) q * gridX F n (i.1,!i.2) := by
  have he : dir i (signedUnit i.1 i.2) = 1 := by
    rcases i with ⟨i,b⟩
    cases b <;> simp [dir,signedUnit]
  rw [gridX, gridTwist_single, he, zpow_one, one_mul, gridX]
  change _ = AddMonoidAlgebra.single (0:Weight n) q *
    AddMonoidAlgebra.single (signedUnit i.1 (!i.2)) 1
  rw [AddMonoidAlgebra.single_mul_single, mul_one, zero_add, signed_flip]

theorem gridTwist_other (hq : q ≠ 0) (i : Fin n × Bool) (j : Fin n) (hj : j ≠ i.1)
    (b : Bool) : gridTwist hq i (gridX F n (j,b)) = gridX F n (j,!b) := by
  have he : dir i (signedUnit j b) = 0 := by simp [dir,signedUnit,hj.symm]
  simp only [gridX, gridTwist_single, he, zpow_zero, one_mul, signed_flip]

theorem twisted_gridPoints (hq : q ≠ 0) (i : Fin n × Bool) :
    TwistedLetters (algebraMap F (GridField F n) q) i (gridPoints F n)
      (twistedEmb hq i ∘ gridX F n) := by
  constructor
  · have hi := eq_inv_of_mul_eq_one_right (prod_flip (gridPoints F n) gridPoints_pair i)
    rw [← hi]
    change gridEmb (gridTwist hq i (gridX F n i)) = _
    rw [gridTwist_self, map_mul, gridEmb_scalar]
    rfl
  · intro j hj b
    change gridEmb (gridTwist hq i (gridX F n (j,b))) = _
    rw [gridTwist_other hq i j hj]
    rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3 Finset

theorem split_pairs {n : ℕ} {M : Type*} [CommMonoid M] (k : Fin n)
    (f : Fin n → Fin n → M) (hs : ∀ i j, f i j = f j i) :
    (∏ p : PairIndex n, f p.1.1 p.1.2) =
      (∏ p : PairIndex n,
        if p.1.1 = k ∨ p.1.2 = k then 1 else f p.1.1 p.1.2) *
        ∏ j ∈ univ.erase k, f k j := by
  classical
  let g : Fin n → M := fun j => f k j
  have hinc : (∏ p : PairIndex n,
      if p.1.1 = k ∨ p.1.2 = k then f p.1.1 p.1.2 else 1) =
      ∏ j ∈ univ.erase k, f k j := by
    calc
      (∏ p : PairIndex n,
          if p.1.1 = k ∨ p.1.2 = k then f p.1.1 p.1.2 else 1) =
        ∏ p : PairIndex n,
          (if p.1.1 = k then g p.1.2 else 1) *
            (if p.1.2 = k then g p.1.1 else 1) := by
              apply Finset.prod_congr rfl
              intro p hp
              by_cases h1 : p.1.1 = k
              · have h2 : p.1.2 ≠ k := by
                  intro he
                  have hp' := p.2
                  rw [h1, he] at hp'
                  exact (lt_irrefl k) hp'
                simp [g, h1, h2]
              · by_cases h2 : p.1.2 = k
                · simp [g, h1, h2, hs]
                · simp [h1, h2]
      _ = ∏ j ∈ univ.erase k, f k j := incident_reindex k g
  rw [← hinc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h : p.1.1 = k ∨ p.1.2 = k
  · simp [h]
  · simp [h]

end BCMacdonald.Ward

/-! The finite product in Lemma 3 and the part away from one
coordinate. Every pair and each of the four signs occurs once. -/
namespace BCMacdonald.Ward
open SD3 Finset
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def gridSingle (a : Fin n × Bool → R) (q s : R) (k : Fin 4 → ℕ) (i : Fin n) :=
  rawFour q s (a (i,true)) (a (i,false)) k

def gridCross (a : Fin n × Bool → R) (q : R) (m : ℕ) (i j : Fin n) :=
  ∏ c : Bool, rawString q (a (j,c)) (a (i,true)) (a (i,false)) m

theorem gridCross_symm (a : Fin n × Bool → R) (q : R) (m : ℕ) (i j : Fin n) :
    gridCross a q m i j = gridCross a q m j i := by
  simp only [gridCross, Fintype.prod_bool, rawString]
  ac_rfl

def gridWeight (a : Fin n × Bool → R) (q s : R) (m : ℕ) (k : Fin 4 → ℕ) :=
  (∏ i, gridSingle a q s k i) * ∏ p : PairIndex n, gridCross a q m p.1.1 p.1.2

def gridRest (a : Fin n × Bool → R) (q s : R) (m : ℕ) (k : Fin 4 → ℕ) (i : Fin n) :=
  (∏ j ∈ univ.erase i, gridSingle a q s k j) *
    ∏ p : PairIndex n, if p.1.1 = i ∨ p.1.2 = i then 1 else gridCross a q m p.1.1 p.1.2

variable {F : Type*} [Field F] {a b : Fin n × Bool → F} {q : F} {i : Fin n × Bool}

theorem gridWeight_split (ha : ∀ j, a (j,true) * a (j,false) = 1)
    (q s : F) (m : ℕ) (k : Fin 4 → ℕ) (i : Fin n × Bool) :
    gridWeight a q s m k = gridRest a q s m k i.1 * rawIncident a q s m k i := by
  have he : rawIncident a q s m k i =
      gridSingle a q s k i.1 * ∏ j ∈ univ.erase i.1, gridCross a q m i.1 j := by
    rw [rawIncident, ← eq_inv_of_mul_eq_one_right (prod_flip a ha i)]
    rcases i with ⟨i,b⟩
    cases b
    · simp only [gridSingle, gridCross, rawFour, rawString, Bool.not_false]
      simp_rw [mul_comm (qString _ (_ * a (i,false)) _) (qString _ (_ * a (i,true)) _)]
    · rfl
  rw [he, gridWeight, ← mul_prod_erase _ _ (mem_univ i.1), split_pairs i.1 _
    (gridCross_symm a q m), gridRest]
  ac_rfl

theorem TwistedLetters.rest (h : TwistedLetters q i a b) (s : F) (m : ℕ) (k : Fin 4 → ℕ) :
    gridRest b q s m k i.1 = gridRest a q s m k i.1 := by
  unfold gridRest
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    simp only [gridSingle, rawFour, rawString, h.2 j (mem_erase.mp hj).1,
      Bool.not_true, Bool.not_false]
    exact prod_congr rfl fun _ _ => mul_comm _ _
  · refine prod_congr rfl fun p _ => ?_
    split
    · rfl
    next hn =>
      have he := not_or.mp hn
      simp only [gridCross, Fintype.prod_bool, rawString, h.2 _ he.1, h.2 _ he.2,
        Bool.not_true, Bool.not_false]
      ac_rfl

end
end BCMacdonald.Ward

/-! Transport the finite products and the deleted alphabet along a
ring map. The target of evaluation may be a Laurent fraction field. -/
namespace BCMacdonald.Ward
open SD3 Finset MvPolynomial
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

theorem map_fourSeeds (φ : R →+* S) (s : R) (i : Fin 4) :
    φ (fourSeeds s i) = fourSeeds (φ s) i := by
  fin_cases i <;> simp [fourSeeds]

theorem map_gridWeight (φ : R →+* S) (a : Fin n × Bool → R) (q s : R) (m : ℕ) (k : Fin 4 → ℕ) :
    φ (gridWeight a q s m k) = gridWeight (φ ∘ a) (φ q) (φ s) m k := by
  simp only [gridWeight, gridSingle, gridCross, rawFour, rawString, qString, map_prod,
    map_mul, map_one, map_sub, map_pow, map_fourSeeds, Function.comp_apply]

theorem map_gridRest (φ : R →+* S) (a : Fin n × Bool → R) (q s : R) (m : ℕ) (k : Fin 4 → ℕ)
    (i : Fin n) : φ (gridRest a q s m k i) = gridRest (φ ∘ a) (φ q) (φ s) m k i := by
  simp only [gridRest, gridSingle, gridCross, rawFour, rawString, qString, map_prod,
    map_mul, map_one, map_sub, map_pow, map_fourSeeds, Function.comp_apply, apply_ite φ]

def gridMoved (a : Fin n × Bool → R) (q s : R) (m : ℕ) (k : Fin 4 → ℕ) (i : Fin n × Bool) :=
  movedFour q s (a i) (a (i.1,!i.2)) k *
    ∏ j ∈ univ.erase i.1, ∏ c : Bool, movedString q (a (j,c)) (a i) (a (i.1,!i.2)) m

def gridDeleted (a : Fin n × Bool → R) (i : Fin n × Bool) (j : ℕ) :=
  ∑ l ∈ univ.erase i.1, (a (l,true)^(j+1) + a (l,false)^(j+1))

theorem map_gridMoved (φ : R →+* S) (a : Fin n × Bool → R) (q s : R) (m : ℕ) (k : Fin 4 → ℕ)
    (i : Fin n × Bool) : φ (gridMoved a q s m k i) = gridMoved (φ ∘ a) (φ q) (φ s) m k i := by
  simp only [gridMoved, movedFour, movedString, qString, map_prod, map_mul, map_one,
    map_sub, map_pow, map_fourSeeds, Function.comp_apply]

variable {F E : Type*} [Field F] [Field E]

def gridTerm (ι : F →+* R) (a : Fin n × Bool → R) (q s : F) (m : ℕ) (k : Fin 4 → ℕ)
    (i : Fin n × Bool) (r : ℕ) (f : MvPolynomial ℕ F) :=
  gridRest a (ι q) (ι s) m k i.1 * (gridMoved a (ι q) (ι s) m k i *
    ((a i)^r-(ι q*a (i.1,!i.2))^r) * eval₂ ι (gridDeleted a i) f)

def fieldTerm (φ : F →+* E) (a : Fin n × Bool → E) (q s : F) (m : ℕ) (k : Fin 4 → ℕ)
    (i : Fin n × Bool) (r : ℕ) (f : MvPolynomial ℕ F) :=
  gridRest a (φ q) (φ s) m k i.1 * (movedIncident a (φ q) (φ s) m k i *
    ((a i)^r-(φ q*(a i)⁻¹)^r) * deletedTest a (MvPolynomial.map φ f) i)

theorem map_gridTerm (ι : F →+* R) (ψ : R →+* E) (φ : F →+* E) (hφ : ψ.comp ι = φ)
    (a : Fin n × Bool → R) (ha : ∀ j, a (j,true) * a (j,false) = 1)
    (q s : F) (m : ℕ) (k : Fin 4 → ℕ) (i : Fin n × Bool) (r : ℕ) (f : MvPolynomial ℕ F) :
    ψ (gridTerm ι a q s m k i r f) = fieldTerm φ (ψ ∘ a) q s m k i r f := by
  have hp (j : Fin n) : (ψ ∘ a) (j,true) * (ψ ∘ a) (j,false) = 1 := by
    simp only [Function.comp_apply, ← map_mul, ha, map_one]
  have hi := eq_inv_of_mul_eq_one_right (prod_flip _ hp i)
  have he (c : F) : ψ (ι c) = φ c := DFunLike.congr_fun hφ c
  have hd : ψ ∘ gridDeleted a i = pairPowers (univ.erase i.1) (ψ ∘ a) := by
    funext j
    simp [gridDeleted, pairPowers]
  rw [gridTerm, fieldTerm, map_mul, map_gridRest, map_mul, map_mul, map_gridMoved,
    eval₂_comp_right, eval₂_map, hφ, hd, deletedTest, pairPowers_erase _ hp, eval_map]
  rw [gridMoved, movedIncident, ← hi]
  simp only [Function.comp_apply, map_sub, map_mul, map_pow, he]

end
end BCMacdonald.Ward

/-! The moved local term is Laurent and changes sign under the
single-coordinate twist. Thus each local term has constant term zero. -/
namespace BCMacdonald.Ward
open SD3 MvPolynomial
noncomputable section

variable {F E : Type*} [Field F] [Field E] {n : ℕ} {q : F}

theorem fieldTerm_neg (φ : F →+* E) (hq : q ≠ 0) (s : F) (m : ℕ) (k : Fin 4 → ℕ)
    (i : Fin n × Bool) (r : ℕ) (f : MvPolynomial ℕ F)
    {a b : Fin n × Bool → E} (ha : ∀ j, a (j,true) * a (j,false) = 1)
    (hb : ∀ j, b (j,true) * b (j,false) = 1) (h : TwistedLetters (φ q) i a b) :
    fieldTerm φ b q s m k i r f = - fieldTerm φ a q s m k i r f := by
  have hq' : φ q ≠ 0 := fun h => hq (φ.injective (h.trans (map_zero φ).symm))
  rw [fieldTerm,fieldTerm,h.rest, h.antisymmetric hq' ha hb, mul_neg]

variable [CharZero F]

theorem grid_local_zero (hq : q ≠ 0) (s : F) (m : ℕ) (k : Fin 4 → ℕ)
    (i : Fin n × Bool) (r : ℕ) (f : MvPolynomial ℕ F)
    (C : GridField F n →ₗ[F] F) (hc : ∀ p : Grid F n, C (gridEmb p) = p 0) :
    C (fieldTerm (algebraMap F (GridField F n)) (gridPoints F n) q s m k i r f) = 0 := by
  let p := gridTerm (algebraMap F (Grid F n)) (gridX F n) q s m k i r f
  let b := twistedEmb hq i ∘ gridX F n
  have hb (j) : b (j,true)*b (j,false)=1 := by
    simp only [b,Function.comp_apply,← map_mul,gridX_pair,map_one]
  have h1 : gridEmb p =
      fieldTerm (algebraMap F (GridField F n)) (gridPoints F n) q s m k i r f :=
    map_gridTerm _ _ _ (gridEmb_comp F n) (gridX F n) gridX_pair q s m k i r f
  have h2 : twistedEmb hq i p =
      -fieldTerm (algebraMap F (GridField F n)) (gridPoints F n) q s m k i r f :=
    (map_gridTerm _ _ _ (twistedEmb_comp hq i) (gridX F n) gridX_pair q s m k i r f).trans
      (fieldTerm_neg _ hq s m k i r f (a := gridPoints F n) gridPoints_pair hb
        (twisted_gridPoints hq i))
  rw [← h1] at h2 ⊢
  have hp : gridTwist hq i p = -p := gridEmb_inj (h2.trans (map_neg gridEmb p).symm)
  rw [hc]
  have hh := gridTwist_ct hq i p
  rw [hp] at hh
  change -(p 0) = p 0 at hh
  exact (mul_eq_zero.mp (show (2:F)*(p 0)=0 by linear_combination -hh)).resolve_left two_ne_zero

def fieldWeight (n : ℕ) (q s : F) (m : ℕ) (k : Fin 4 → ℕ) :=
  gridWeight (gridPoints F n) (algebraMap F (GridField F n) q) (algebraMap F (GridField F n) s) m k

theorem grid_test {s : F} (hs : s^2 = q) (hq : q ≠ 0) {m : ℕ} (h1 : q^m ≠ 1)
    (hn : 0 < n) (k : Fin 4 → ℕ) (r : ℕ) (f : MvPolynomial ℕ F)
    (C : GridField F n →ₗ[F] F) (hc : ∀ p : Grid F n, C (gridEmb p) = p 0) :
    weightedSample C (fieldWeight n q s m k) (gridPoints F n)
      (polynomialRow q (q^m) ((q^m)^n) (lettersFour (endLetters q s k)) r f) = 0 := by
  letI : CharZero (GridField F n) :=
    (RingHom.charZero_iff (algebraMap F (GridField F n)).injective).mp inferInstance
  have ht := pow_ne_zero m hq
  have L : PairData (gridPoints F n) (algebraMap F (GridField F n) q ^ m) := by
    rw [← map_pow]
    exact gridPairData hn ht h1
  let rest := fun i : Fin n × Bool =>
    gridRest (gridPoints F n) (algebraMap F (GridField F n) q) (algebraMap F (GridField F n) s) m k i.1
  exact weightedSample_test hs ht h1 k L _ rest
    (gridWeight_split (a := gridPoints F n) gridPoints_pair _ _ m k) C r f
    (fun i => grid_local_zero hq s m k i r f C hc)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open AddMonoidAlgebra Finset
noncomputable section

theorem grid_square_sum {F G : Type*} [Field F] [AddCommGroup G]
    {f g : AddMonoidAlgebra F G} (hg : ∀ w, g (-w) = f w) :
    (f*g) 0 = ∑ w ∈ f.support, (f w)^2 := by
  classical
  rw [mul_apply_left]
  simp only [Finsupp.sum]
  apply sum_congr rfl
  intro w hw
  have h := hg w
  simpa only [zero_add, add_zero, pow_two] using congrArg (fun z => f w * z) h

theorem grid_square_ct {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {G : Type*} [AddCommGroup G] {f g : AddMonoidAlgebra F G}
    (hf : f ≠ 0) (hg : ∀ w, g (-w) = f w) : (f*g) 0 ≠ 0 := by
  rw [grid_square_sum hg]
  have hs : 0 < ∑ w ∈ f.support, (f w)^2 := by
    exact Finset.sum_pos (fun w hw => sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hw))
      (Finsupp.support_nonempty_iff.mpr hf)
  exact ne_of_gt hs

end
end BCMacdonald.Ward

/-! Split the full product as H(x) H(x⁻¹). Its Laurent constant
term is a sum of squares. This identity does not require distinct seeds. -/
namespace BCMacdonald.Ward
open SD3 Finset
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def gridSide (a : Fin n × Bool → R) (q s : R) (m : ℕ) (k : Fin 4 → ℕ) (b : Bool) :=
  (∏ i, ∏ l, qString q (fourSeeds s l * a (i,b)) (k l)) *
    ∏ p : PairIndex n, ∏ c : Bool, qString q (a (p.val.2,c) * a (p.val.1,b)) m

theorem gridWeight_sides (a : Fin n × Bool → R) (q s : R) (m : ℕ) (k : Fin 4 → ℕ) :
    gridWeight a q s m k = gridSide a q s m k true * gridSide a q s m k false := by
  simp only [gridWeight, gridSingle,gridCross,gridSide,rawFour,rawString,prod_mul_distrib]
  ac_rfl

def gridNormalizer (n m : ℕ) (k : Fin 4 → ℕ) (s : R) : R :=
  (gridWeight (gridX R n) (algebraMap R (Grid R n) (s^2)) (algebraMap R (Grid R n) s) m k) 0

variable {F : Type*} [Field F]

theorem gridTwist_one_apply (i : Fin n × Bool) (p : Grid F n) (w : Weight n) :
    (gridTwist (one_ne_zero : (1:F) ≠ 0) i p) (-w) = p w := by
  classical
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v c =>
    rw [gridTwist_single]
    by_cases h : v = w
    · subst v
      simp
    · simp [Ne.symm h]

theorem gridTwist_one_X (i : Fin n × Bool) (j : Fin n) (c : Bool) :
    gridTwist (one_ne_zero : (1:F) ≠ 0) i (gridX F n (j,c)) = gridX F n (j,!c) := by
  simp [gridX,gridTwist_single,signed_flip]

theorem gridSide_reverse (i : Fin n × Bool) (q s : F) (m : ℕ) (k : Fin 4 → ℕ) :
    gridTwist (one_ne_zero : (1:F) ≠ 0) i (gridSide (gridX F n) (algebraMap F (Grid F n) q)
      (algebraMap F (Grid F n) s) m k true) =
      gridSide (gridX F n) (algebraMap F (Grid F n) q) (algebraMap F (Grid F n) s) m k false := by
  have hs (l : Fin 4) :
      gridTwist (one_ne_zero : (1:F) ≠ 0) i (fourSeeds (algebraMap F (Grid F n) s) l) =
        fourSeeds (algebraMap F (Grid F n) s) l := by
    fin_cases l <;> simp [fourSeeds,gridTwist_single]
  simp only [gridSide,qString,map_prod,map_mul,map_sub,map_one,map_pow,hs,
    gridTwist_one_X,AlgHom.commutes,Bool.not_true]
  congr 1
  refine prod_congr rfl fun p _ => ?_
  simp only [Fintype.prod_bool, Bool.not_true, Bool.not_false]
  exact mul_comm _ _

theorem grid_mono_ne (c : F) {w : Weight n} (hw : w ≠ 0) :
    1 - algebraMap F (Grid F n) c * AddMonoidAlgebra.single w 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  change (1:Grid F n) = AddMonoidAlgebra.single (0:Weight n) c *
    AddMonoidAlgebra.single w 1 at he
  rw [AddMonoidAlgebra.single_mul_single,zero_add] at he
  have hh := congrArg (fun z : Grid F n => z 0) he
  simp [AddMonoidAlgebra.one_def,hw.symm] at hh

theorem gridSide_ne (n : ℕ) (q s : F) (m : ℕ) (k : Fin 4 → ℕ) :
    gridSide (gridX F n) (algebraMap F (Grid F n) q) (algebraMap F (Grid F n) s) m k true ≠ 0 := by
  unfold gridSide
  apply mul_ne_zero
  · refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun l _ =>
      prod_ne_zero_iff.mpr fun j _ => ?_
    rw [← map_fourSeeds, mul_right_comm, ← map_pow, ← map_mul, gridX]
    apply grid_mono_ne
    intro he
    have hh := congrFun he i
    simp [signedUnit] at hh
  · refine prod_ne_zero_iff.mpr fun p _ => prod_ne_zero_iff.mpr fun c _ =>
      prod_ne_zero_iff.mpr fun j _ => ?_
    rw [gridX,gridX,AddMonoidAlgebra.single_mul_single,one_mul,mul_comm _ (_ ^ j),← map_pow]
    apply grid_mono_ne
    intro he
    have hh := congrFun he p.val.1
    simp [signedUnit, ne_of_lt p.property] at hh

theorem gridNormalizer_ordered [LinearOrder F] [IsStrictOrderedRing F]
    (hn : 0 < n) (m : ℕ) (k : Fin 4 → ℕ) (s : F) : gridNormalizer n m k s ≠ 0 := by
  rw [gridNormalizer, gridWeight_sides]
  apply grid_square_ct (gridSide_ne n (s^2) s m k)
  intro w
  rw [← gridSide_reverse (⟨0,hn⟩,true),gridTwist_one_apply]

end
end BCMacdonald.Ward

/-! The normalizer is polynomial in the formal square root s.
Specialization at s = 1 proves this polynomial nonzero over ℚ.
No Ward equation or rational denominator is specialized there. -/
namespace BCMacdonald.Ward
open SD3 Polynomial
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_gridNormalizer (φ : R →+* S) (n m : ℕ) (k : Fin 4 → ℕ) (s : R) :
    φ (gridNormalizer n m k s) = gridNormalizer n m k (φ s) := by
  let ψ := AddMonoidAlgebra.mapRangeRingHom (Weight n) φ
  have ha (x : R) : ψ (algebraMap R (Grid R n) x) = algebraMap S (Grid S n) (φ x) :=
    AddMonoidAlgebra.mapRangeRingHom_single φ (0 : Weight n) x
  have hx : ψ ∘ gridX R n = gridX S n := by
    funext j
    simp [ψ, gridX]
  unfold gridNormalizer
  rw [← AddMonoidAlgebra.mapRangeRingHom_apply φ, map_gridWeight,
    hx, ha, ha, map_pow]

theorem gridNormalizer_poly_ne {n : ℕ} (hn : 0 < n) (m : ℕ) (k : Fin 4 → ℕ) :
    gridNormalizer n m k (X : ℚ[X]) ≠ 0 := by
  intro h
  have he := map_gridNormalizer (aeval (1:ℚ)).toRingHom n m k (X : ℚ[X])
  rw [h, map_zero] at he
  exact gridNormalizer_ordered hn m k _ he.symm

variable {F : Type*} [Field F] [CharZero F] {s : F}

theorem gridNormalizer_ne (hs : Transcendental ℚ s) {n : ℕ} (hn : 0 < n)
    (m : ℕ) (k : Fin 4 → ℕ) : gridNormalizer n m k s ≠ 0 := by
  have he := map_gridNormalizer (aeval (R := ℚ) s).toRingHom n m k (X : ℚ[X])
  change aeval s (gridNormalizer n m k (X : ℚ[X])) = gridNormalizer n m k (aeval s (X : ℚ[X])) at he
  rw [aeval_X] at he
  intro h
  exact gridNormalizer_poly_ne hn m k
    (transcendental_iff_injective.mp hs (he.trans (h.trans (map_zero _).symm)))

theorem square_powers_inj (hs : Transcendental ℚ s) :
    Function.Injective (fun n : ℕ => (s^2)^n) := by
  intro i j h
  have he : aeval s ((X : ℚ[X])^(2*i)) = aeval s ((X : ℚ[X])^(2*j)) := by
    simpa only [map_pow, aeval_X, pow_mul] using h
  have hd := congrArg natDegree (transcendental_iff_injective.mp hs he)
  simp only [natDegree_X_pow] at hd
  omega

end
end BCMacdonald.Ward

/-! Lemma 3. Construct the sample functionals from finite Laurent
products, then use determinant transfer. The ordinary type A data
and nonzero diagonals are required only at the target. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {s : F}

theorem fourSeeds_ne (hs : s ≠ 0) : ∀ i, fourSeeds s i ≠ 0 := by
  intro i
  fin_cases i <;> simp [fourSeeds,hs]

theorem seed_ne (hs : Transcendental ℚ s) : s ≠ 0 := by
  intro h
  subst s
  exact hs isAlgebraic_zero

omit [CharZero F] in
theorem grid_weight_ct {n : ℕ} (C : GridField F n →ₗ[F] F)
    (hc : ∀ p : Grid F n, C (gridEmb p) = p 0) (m : ℕ) (k : Fin 4 → ℕ) (s : F) :
    C (fieldWeight n (s^2) s m k) = gridNormalizer n m k s := by
  rw [gridNormalizer, ← hc, map_gridWeight, gridEmb_scalar, gridEmb_scalar]
  rfl

theorem stringSamples_of_transcendental (hs : Transcendental ℚ s) :
    StringSamples (s^2) (fourSeeds s) := by
  intro m n k hm hn _
  have hq : s^2 ≠ 0 := pow_ne_zero _ (seed_ne hs)
  have h1 : (s^2)^m ≠ 1 := by
    intro he
    have := square_powers_inj hs (show (s^2)^m = (s^2)^0 from he.trans (pow_zero _).symm)
    omega
  obtain ⟨C,hc⟩ := gridCT_exists F n
  refine ⟨weightedSample C (fieldWeight n (s^2) s m k) (gridPoints F n), ?_, fun r _ f => ?_⟩
  · rw [weightedSample_one, grid_weight_ct C hc]
    exact gridNormalizer_ne hs hn m k
  · exact grid_test rfl hq h1 hn k r f C hc

variable {I : Type*} [Preorder I] {P : Module.Basis I F (MvPolynomial ℕ F)}
  {wt : I → ℕ} {lam : I → ℕ → ℕ} {cut : I → ℕ} {e : I} {q t : F}

theorem ward_all_rows [DecidableEq F] (hs : Transcendental ℚ s) (hsq : s^2 = q)
    (hq : q ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1)
    (H : VertexData P wt lam cut q⁻¹ t) (G : VertexData P wt lam cut q t⁻¹) (h0 : P e = 1)
    (hw : ∀ n, {i | wt i ≤ n}.Finite)
    (T a b c d : F)
    (hne : ∀ i, i ≠ e → boxEigen q t (boundaryOmega t T a b c d) (lam i) (cut i) ≠ 0)
    (r : ℕ) (hr : 0 < r) (f : MvPolynomial ℕ F) :
    (ward_deleting hq ht h1 T a b c d H G h0 hne).functional
      (polynomialRow q t T (fourNumerL a b c d) r f) = 0 := by
  subst q
  exact transfer_levels hq ht h1 (square_powers_inj hs) H G h0 hw T a b c d hne
    (fourSeeds s) (fourSeeds_ne (seed_ne hs)) (stringSamples_of_transcendental hs) r hr f

end
end BCMacdonald.Ward

/-! The all-row theorem with generic boundary data. There is no
remaining sample or individual diagonal test in the hypotheses. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {s : F}
variable {I : Type*} [Preorder I] {P : Module.Basis I F (MvPolynomial ℕ F)}
  {wt : I → ℕ} {lam : I → ℕ → ℕ} {cut : I → ℕ} {e : I} {q t : F}

theorem generic_ward_rows [DecidableEq F] (hs : Transcendental ℚ s) (hsq : s^2 = q)
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (H : VertexData P wt lam cut q⁻¹ t) (G : VertexData P wt lam cut q t⁻¹) (h0 : P e = 1)
    (hw : ∀ n, {i | wt i ≤ n}.Finite)
    (hc : ∀ i, i ≠ e → (diagramCells (lam i) (cut i)).Nonempty)
    (T a b c d : F) {K : Subfield F} (hqK : q ∈ K) (htK : t ∈ K)
    (hΩ : boundaryOmega t T a b c d ∉ K)
    (r : ℕ) (hr : 0 < r) (f : MvPolynomial ℕ F) :
    (ward_deleting (q := q) (t := t) (h.ne_zero 0) (h.ne_zero 1) ht1 T a b c d H G h0
      (fun i hi => boxEigen_generic h hq1 ht1 hqK htK hΩ (hc i hi))).functional
      (polynomialRow q t T (fourNumerL a b c d) r f) = 0 :=
  ward_all_rows hs hsq (h.ne_zero 0) (h.ne_zero 1) ht1 H G h0 hw T a b c d
    (fun i hi => boxEigen_generic h hq1 ht1 hqK htK hΩ (hc i hi)) r hr f

theorem existsUnique_generic_rows [DecidableEq F] (hs : Transcendental ℚ s) (hsq : s^2 = q)
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (H : VertexData P wt lam cut q⁻¹ t) (G : VertexData P wt lam cut q t⁻¹) (h0 : P e = 1)
    (hw : ∀ n, {i | wt i ≤ n}.Finite)
    (hc : ∀ i, i ≠ e → (diagramCells (lam i) (cut i)).Nonempty)
    (T a b c d : F) {K : Subfield F} (hqK : q ∈ K) (htK : t ∈ K)
    (hΩ : boundaryOmega t T a b c d ∉ K) :
    ∃! L : MvPolynomial ℕ F →ₗ[F] F, L 1 = 1 ∧
      ∀ r : ℕ, 0 < r → ∀ f, L (polynomialRow q t T (fourNumerL a b c d) r f) = 0 := by
  have hq : q ≠ 0 := h.ne_zero 0
  have ht : t ≠ 0 := h.ne_zero 1
  have hne := fun i hi => boxEigen_generic h hq1 ht1 hqK htK hΩ (hc i hi)
  let A := ward_deleting hq ht ht1 T a b c d H G h0 hne
  refine ⟨A.functional, ⟨?_, ?_⟩, ?_⟩
  · simpa only [h0] using A.functional_spec.1
  · exact generic_ward_rows hs hsq h hq1 ht1 H G h0 hw hc T a b c d hqK htK hΩ
  · intro L hL
    exact rows_determine hq ht ht1 T a b c d H G h0 hne L hL.1 hL.2

end
end BCMacdonald.Ward
