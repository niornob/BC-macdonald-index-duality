import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Data.Fintype.Prod
import Mathlib.RingTheory.PowerSeries.Inverse
import Proof.Alphabets
import Proof.Normalization

/-! Character evaluation of the index's actual weight lattice. The
variable of the formal power series is v, so a pair contributes one
power of v (the paper's s²). -/
namespace BCMacdonald.Kernel
open PowerSeries Alphabet
noncomputable section

variable {K ι : Type*} [Field K] {n : ℕ}

theorem sums_ofFn (x : Fin n → K) (i : ℕ) :
    sums (List.ofFn x) i = ∑ j : Fin n, x j ^ (i+1) := by
  rw [sums, Alphabet.power, List.map_ofFn, Fin.sum_ofFn]
  rfl

/-- A multiplicative character of the additive lattice. -/
structure Character (n : ℕ) (K : Type*) [Field K] where
  val : SD3.Weight n → K
  unit : val 0 = 1
  add : ∀ a b, val (a+b) = val a * val b

namespace Character
variable (χ : Character n K)

def signed (j : Fin n) (s : Bool) := χ.val (SD3.signedUnit j s)

def torus := List.ofFn (fun j => χ.signed j true) ++ List.ofFn (fun j => χ.signed j false)

def block (r : ℕ) (j : Fin n) := ∑ s : Bool, χ.signed j s ^ r

theorem inverse_pair (j : Fin n) : χ.signed j true * χ.signed j false = 1 := by
  have hz : SD3.signedUnit j true + SD3.signedUnit j false = 0 := by
    funext a
    by_cases h : a = j <;> simp [SD3.signedUnit,h]
  rw [signed,signed, ← χ.add, hz, χ.unit]

theorem torus_sums (i : ℕ) : sums χ.torus i = ∑ j, χ.block (i+1) j := by
  rw [torus, sums_append, Pi.add_apply, sums_ofFn, sums_ofFn, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (Fintype.sum_bool (fun s => χ.signed j s ^ (i+1))).symm

theorem block_square (i : ℕ) (j : Fin n) :
    (χ.block (i+1) j)^2 = χ.block (2*i+1+1) j + 2 := by
  rw [block, block, Fintype.sum_bool, Fintype.sum_bool,
    show 2*i+1+1 = (i+1)*2 by omega, pow_mul, pow_mul]
  have e : χ.signed j true ^ (i+1) * χ.signed j false ^ (i+1) = 1 := by
    rw [← mul_pow, χ.inverse_pair, one_pow]
  linear_combination 2 * e

def rootSums (c : ℤ) := ∑ l : SD3.Label n, letter (χ.val (SD3.root c l))

theorem rootSums_apply (c : ℤ) (i : ℕ) :
    χ.rootSums c i = ∑ l : SD3.Label n, χ.val (SD3.root c l) ^ (i+1) := by
  rw [rootSums, Finset.sum_apply]
  rfl

end Character

variable [CharZero K]

theorem series_sum (q t : K) (s : Finset ι) (f : ι → ℕ → K) :
    series q t (∑ i ∈ s, f i) = ∏ i ∈ s, series q t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [series_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, series_add, ih]

theorem series_nsmul (q t : K) (n : ℕ) (z : ℕ → K) :
    series q t (n • z) = (series q t z)^n := by
  induction n with
  | zero => simp [series_zero]
  | succ n ih => rw [succ_nsmul, series_add, ih, pow_succ]

theorem series_roots {q t : K} (hq : UnitsAt q) (ht : UnitsAt t)
    (χ : Character n K) (c : ℤ) :
    series q t (n • letter 1 + χ.rootSums c) =
      (phi q t 1)^n * ∏ l : SD3.Label n, phi q t (χ.val (SD3.root c l)) := by
  rw [series_add, series_nsmul, series_letter hq ht, Character.rootSums, series_sum]
  simp_rw [series_letter hq ht]

end
end BCMacdonald.Kernel

/-! A coefficient of a finite product ∏ (1−x)/(1−vx). Each slot has a
numerator bit and a denominator degree. The bound b is local and exact. -/
namespace BCMacdonald.Kernel
open PowerSeries
noncomputable section

variable {K ι : Type*} [Field K]

def slot (x : K) := C (1-x) * geom x

def localTerm {b : ℕ} (x : K) (y : Bool × Fin (b+1)) :=
  (-1 : K)^y.1.toNat * x^(y.1.toNat + y.2.val)

def truncated (x : K) (b : ℕ) :=
  ∑ y : Bool × Fin (b+1), C (localTerm x y) * X^y.2.val

theorem coeff_truncated (x : K) (b d : ℕ) (hd : d ≤ b) :
    coeff d (slot x) = coeff d (truncated x b) := by
  let k : Fin (b+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  have oneBit (s : Bool) :
      (∑ j : Fin (b+1), coeff d (C (localTerm x (s,j)) * X^j.val)) =
        localTerm x (s,k) := by
    rw [Finset.sum_eq_single k]
    · rw [coeff_C_mul_X_pow, if_pos (show d = k.val from rfl)]
    · intro j _ hj
      rw [coeff_C_mul_X_pow, if_neg (show d ≠ j.val from fun e => hj (Fin.ext e.symm))]
    · simp
  rw [slot, coeff_C_mul, geom, coeff_mk, truncated, map_sum, Fintype.sum_prod_type,
    Fintype.sum_bool, oneBit true, oneBit false]
  simp [localTerm, k, pow_add]
  ring

theorem coeff_prod_congr (s : Finset ι) (f g : ι → PowerSeries K) (b : ℕ)
    (h : ∀ i ∈ s, ∀ d ≤ b, coeff d (f i) = coeff d (g i)) :
    ∀ d ≤ b, coeff d (∏ i ∈ s, f i) = coeff d (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro d hd
    rw [Finset.prod_insert hi, Finset.prod_insert hi, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro jk hjk
    have e := Finset.mem_antidiagonal.mp hjk
    rw [h i (Finset.mem_insert_self _ _) _ (by omega),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) _ (by omega)]

theorem slots_coeff [Fintype ι] [DecidableEq ι] (f : ι → K) (b : ℕ) :
    coeff b (∏ i, slot (f i)) =
      ∑ y : ι → Bool × Fin (b+1),
        if b = ∑ i, (y i).2.val then ∏ i, localTerm (f i) (y i) else 0 := by
  rw [coeff_prod_congr Finset.univ _ (fun i => truncated (f i) b) b
    (fun i _ d hd => coeff_truncated _ _ d hd) b le_rfl]
  unfold truncated
  rw [Fintype.prod_sum, map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, coeff_C_mul_X_pow]

end
end BCMacdonald.Kernel

/-! The finite product over root and level pairs is expanded using exactly the
configuration type of SD3.Fixed. We keep the torus character visible. -/
namespace BCMacdonald.Kernel
open PowerSeries SD3 SD3.Fixed
noncomputable section

variable {K ι : Type*} [Field K] {n m b : ℕ}

namespace Character
variable (χ : Character n K)

theorem val_sum (s : Finset ι) (f : ι → Weight n) :
    χ.val (∑ i ∈ s, f i) = ∏ i ∈ s, χ.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [χ.unit]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, χ.add, ih]

theorem val_nsmul (k : ℕ) (w : Weight n) : χ.val (k • w) = χ.val w ^ k := by
  induction k with
  | zero => simp [χ.unit]
  | succ k ih => rw [succ_nsmul, χ.add, ih, pow_succ]

def site (q : K) (c : ℤ) (i : Slot n m) := q^i.2.val * χ.val (root c i.1)

theorem val_config (c : ℤ) (y : Config n m b) :
    χ.val (Fixed.weight c y) =
      ∏ i, χ.val (root c i.1) ^ ((y i).1.toNat + (y i).2.val) := by
  have hw : Fixed.weight c y =
      ∑ i, ((y i).1.toNat + (y i).2.val) • root c i.1 := by
    funext j
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_add]
  rw [hw, χ.val_sum]
  exact Finset.prod_congr rfl fun i _ => χ.val_nsmul _ _

theorem config_product (q : K) (c : ℤ) (y : Config n m b) :
    (∏ i, localTerm (χ.site q c i) (y i)) =
      (-1 : K)^bits y * q^qDeg y * χ.val (Fixed.weight c y) := by
  rw [χ.val_config]
  simp only [localTerm, site, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, bits, qDeg, mul_assoc]

/-- At fixed m the whole integrand is a finite product of formal series
in v. No constant term has yet been taken. -/
def integrand (q : K) (c : ℤ) (m : ℕ) :=
  ∏ i : Slot n m, slot (χ.site q c i)

theorem integrand_coeff (q : K) (c : ℤ) (m b : ℕ) :
    PowerSeries.coeff b (χ.integrand q c m) =
      ∑ y : Config n m b, if vDeg y = b then
        (-1 : K)^bits y * q^qDeg y * χ.val (Fixed.weight c y) else 0 := by
  rw [integrand, slots_coeff]
  apply Finset.sum_congr rfl
  intro y _
  rw [χ.config_product q c y]
  simp only [vDeg, eq_comm (a := b)]

end Character
end
end BCMacdonald.Kernel

namespace SD3.Graded

abbrev Power (n : ℕ) := ℤ × ℤ × Weight n
abbrev Poly (n : ℕ) := AddMonoidAlgebra ℤ (Power n)

variable {n : ℕ}

noncomputable def atom (u : Power n) (a : ℤ) : Poly n := AddMonoidAlgebra.single u a

theorem atom_mul (u w : Power n) (a b : ℤ) :
    atom u a * atom w b = atom (u+w) (a*b) := by
  simp [atom]

def readCT (N b : ℤ) : Poly n →+ ℤ where
  toFun f := f (N,b,0)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem readCT_atom (N b : ℤ) (u : Power n) (a : ℤ) :
    readCT N b (atom u a) = if u = (N,b,0) then a else 0 := by
  exact AddMonoidAlgebra.single_apply

end SD3.Graded

namespace BCMacdonald.Kernel.Formal
open SD3 SD3.Graded
noncomputable section

abbrev K (n : ℕ) := FractionRing (Poly n)

variable {n : ℕ}

abbrev embed : Poly n →+* K n := algebraMap (Poly n) (K n)
theorem injective : Function.Injective (embed (n := n)) :=
  IsFractionRing.injective _ _

theorem char_zero (n : ℕ) : CharZero (K n) := by
  apply (RingHom.charZero_iff (injective (n := n))).mp
  constructor
  intro i j h
  have e := congrArg (readCT (n := n) 0 0) h
  change readCT 0 0 (atom (0 : Power n) i) = readCT 0 0 (atom (0 : Power n) j) at e
  simpa [readCT_atom, Prod.mk_zero_zero] using e

def Q (n : ℕ) := embed (atom ((1,0,0) : Power n) 1)

def torus (n : ℕ) : Character n (K n) where
  val w := embed (atom (0,0,w) 1)
  unit := map_one embed
  add a b := by rw [← map_mul, atom_mul, one_mul]; rfl

theorem q_pow (n j : ℕ) : Q n ^ j = embed (atom ((j,0,0) : Power n) 1) := by
  rw [Q, ← map_pow, atom, AddMonoidAlgebra.single_pow, one_pow]
  simp [Prod.smul_mk, atom]

theorem q_units (n : ℕ) : UnitsAt (Q n) := by
  intro r hr hz
  have e := sub_eq_zero.mp hz
  rw [q_pow, ← map_one embed] at e
  have f := congrArg (readCT (n := n) 0 0) (injective e)
  change readCT 0 0 (atom (0 : Power n) 1) = readCT 0 0 (atom ((r,0,0) : Power n) 1) at f
  simp [readCT_atom, Prod.mk_zero_zero, Nat.ne_of_gt hr] at f

def slice (n : ℕ) (c : ℤ) (m b : ℕ) : Poly n :=
  ∑ y : Fixed.Config n m b, if Fixed.vDeg y = b then
    atom (Fixed.qDeg y,0,Fixed.weight c y) ((-1 : ℤ)^Fixed.bits y) else 0

theorem read_slice (n : ℕ) (c : ℤ) (m N b : ℕ) :
    readCT N 0 (slice n c m b) = Fixed.coeff n c m N b := by
  rw [slice, map_sum, Fixed.coeff]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hv : Fixed.vDeg y = b
  · simp [hv,Fixed.term,readCT_atom]
  · simp [hv,Fixed.term]

theorem signed_monomial (w : Weight n) (r j : ℕ) :
    (-1 : K n)^r * Q n ^ j * (torus n).val w =
      embed (atom (j,0,w) ((-1 : ℤ)^r)) := by
  have sign : (-1 : K n) = embed (atom (0 : Power n) (-1)) := by
    rw [atom, AddMonoidAlgebra.single_neg, map_neg]
    exact congrArg Neg.neg (map_one embed).symm
  rw [sign, q_pow, torus, ← map_pow, ← map_mul, ← map_mul]
  simp only [atom, AddMonoidAlgebra.single_pow, smul_zero, zero_add,
    AddMonoidAlgebra.single_mul_single, mul_one]
  simp

theorem coeff_integrand (n : ℕ) (c : ℤ) (m b : ℕ) :
    PowerSeries.coeff b ((torus n).integrand (Q n) c m) = embed (slice n c m b) := by
  rw [Character.integrand_coeff, slice, map_sum]
  apply Finset.sum_congr rfl
  intro y _
  split
  · exact signed_monomial _ _ _
  · exact (map_zero _).symm

end
end BCMacdonald.Kernel.Formal

namespace BCMacdonald.Kernel

open Finset
noncomputable section

theorem square_sum {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) :
    (∑ i, a i)^2 = (∑ i, (a i)^2) +
      2 * ∑ ij : SD3.PairIndex n, a ij.val.1 * a ij.val.2 := by
  classical
  have hpair : (∑ ij : SD3.PairIndex n, a ij.val.1 * a ij.val.2) =
      ∑ ij : Fin n × Fin n, if ij.1 < ij.2 then a ij.1 * a ij.2 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun ij : Fin n × Fin n => ij.1 < ij.2)
      _ (fun ij => by simp) (fun ij => a ij.1 * a ij.2)).symm
  have hfull : (∑ i, a i)^2 =
      ∑ ij : Fin n × Fin n, a ij.1 * a ij.2 := by
    rw [pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have hdiag : (∑ i, (a i)^2) =
      ∑ ij : Fin n × Fin n, if ij.1 = ij.2 then (a ij.1)^2 else 0 := by
    rw [Fintype.sum_prod_type]
    simp
  have hsplit : (∑ ij : Fin n × Fin n, a ij.1 * a ij.2) =
      (∑ ij : Fin n × Fin n, if ij.1 = ij.2 then (a ij.1)^2 else 0) +
        (∑ ij : Fin n × Fin n, if ij.1 < ij.2 then a ij.1 * a ij.2 else 0) +
        (∑ ij : Fin n × Fin n, if ij.2 < ij.1 then a ij.1 * a ij.2 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.ne, not_lt_of_ge hij.le]
    · simp [hij, pow_two]
    · simp [hij, hij.ne', not_lt_of_ge hij.le]
  have hswap : (∑ ij : Fin n × Fin n, if ij.2 < ij.1 then a ij.1 * a ij.2 else 0) =
      ∑ ij : Fin n × Fin n, if ij.1 < ij.2 then a ij.1 * a ij.2 else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  rw [hfull, hsplit, hdiag, hpair, hswap]
  ring

end
end BCMacdonald.Kernel

namespace BCMacdonald.Kernel

open scoped BigOperators

theorem label_sum {n : ℕ} {K : Type*} [Field K]
    (χ : SD3.Weight n → K)
    (hmul : ∀ a b, χ (a + b) = χ a * χ b)
    (scale : ℤ) (r : ℕ) :
    (∑ l : SD3.Label n, χ (SD3.root scale l)^r) =
      (∑ i : Fin n, ∑ s : Bool,
        χ (SD3.root scale (.inl (i, s)))^r) +
      ∑ ij : SD3.PairIndex n,
        (∑ s : Bool, χ (SD3.signedUnit ij.val.1 s)^r) *
        (∑ s : Bool, χ (SD3.signedUnit ij.val.2 s)^r) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro ij hij
    simp only [Fintype.sum_prod_type]
    calc
      (∑ s : Bool, ∑ t : Bool,
          χ (SD3.root scale (Sum.inr (ij, s, t)))^r) =
        ∑ s : Bool, ∑ t : Bool,
          χ (SD3.signedUnit ij.val.1 s)^r *
            χ (SD3.signedUnit ij.val.2 t)^r := by
              apply Finset.sum_congr rfl
              intro s hs
              apply Finset.sum_congr rfl
              intro t ht
              rw [SD3.root, hmul, mul_pow]
      _ = (∑ s : Bool, χ (SD3.signedUnit ij.val.1 s)^r) *
          (∑ t : Bool, χ (SD3.signedUnit ij.val.2 t)^r) :=
            (Finset.sum_mul_sum _ _ _ _).symm

theorem single_one {n : ℕ} (i : Fin n) (s : Bool) :
    SD3.root 1 (.inl (i, s)) = SD3.signedUnit i s := by
  funext t
  simp [SD3.root, SD3.signedUnit]

theorem single_two {n : ℕ} (i : Fin n) (s : Bool) :
    SD3.root 2 (.inl (i, s)) = SD3.signedUnit i s + SD3.signedUnit i s := by
  funext t
  by_cases ht : t = i
  · simp [SD3.root, SD3.signedUnit, ht]
    cases s <;> norm_num
  · simp [SD3.root, SD3.signedUnit, ht]

end BCMacdonald.Kernel

/-! The two letter products of equation (3), before applying any
constant-term functional. All labels are the ones in SD3.Spec. -/
namespace BCMacdonald.Kernel
open PowerSeries Alphabet
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

namespace Character
variable (χ : Character n K)

def pairPower (r : ℕ) :=
  ∑ ij : SD3.PairIndex n, χ.block r ij.val.1 * χ.block r ij.val.2

theorem single_B (i : ℕ) :
    χ.rootSums 1 i = sums χ.torus i + χ.pairPower (i+1) := by
  rw [rootSums_apply, label_sum χ.val χ.add, torus_sums]
  simp only [single_one]
  rfl

theorem single_C (i : ℕ) :
    χ.rootSums 2 i = sums χ.torus (2*i+1) + χ.pairPower (i+1) := by
  rw [rootSums_apply, label_sum χ.val χ.add, torus_sums]
  have sq (j : Fin n) (s : Bool) :
      χ.val (SD3.root 2 (.inl (j,s)))^(i+1) = χ.signed j s ^ (2*i+1+1) := by
    rw [single_two, χ.add, ← pow_two, ← pow_mul, signed, show 2*(i+1) = 2*i+1+1 by omega]
  simp only [sq]
  rfl

theorem torus_square (i : ℕ) :
    (sums χ.torus i)^2 = sums χ.torus (2*i+1) + 2 * ((n : K) + χ.pairPower (i+1)) := by
  rw [torus_sums, square_sum, torus_sums]
  simp_rw [block_square, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pairPower]
  ring

variable [CharZero K]

theorem strict_sums : sums (strictPairs (1 :: χ.torus)) =
    n • letter 1 + χ.rootSums 1 := by
  funext i
  rw [strictPairs, sums_append, sums_scale, Pi.add_apply, Pi.mul_apply,
    Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, letter, one_pow, single_B]
  apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
  have e := strict_power χ.torus i
  rw [χ.torus_square] at e
  linear_combination e

theorem weak_sums : sums (weakPairs χ.torus) =
    n • letter 1 + χ.rootSums 2 := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, letter, one_pow, single_C]
  apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
  have e := weak_power χ.torus i
  rw [χ.torus_square] at e
  linear_combination e

end Character

variable {q t : K}

/-- The v-dependent factors in the unnormalized integrand. -/
def rootProduct (q t : K) (χ : Character n K) (c : ℤ) :=
  ∏ l : SD3.Label n, phi q t (χ.val (SD3.root c l))

theorem root_specialize (hq : UnitsAt q) (m : ℕ) (χ : Character n K) (c : ℤ) :
    rootProduct q (q^m) χ c =
      ∏ l : SD3.Label n, ∏ j ∈ Finset.range m, geom (q^j * χ.val (SD3.root c l)) := by
  unfold rootProduct
  simp_rw [phi_specialize hq]
  rfl

variable [CharZero K]

theorem strict_B (hq : UnitsAt q) (ht : UnitsAt t) (χ : Character n K) :
    strict q t (1 :: χ.torus) = (phi q t 1)^n * rootProduct q t χ 1 := by
  rw [strict, ← series_list hq ht, χ.strict_sums]
  exact series_roots hq ht χ 1

theorem weak_C (hq : UnitsAt q) (ht : UnitsAt t) (χ : Character n K) :
    weak q t χ.torus = (phi q t 1)^n * rootProduct q t χ 2 := by
  rw [weak, ← series_list hq ht, χ.weak_sums]
  exact series_roots hq ht χ 2

end
end BCMacdonald.Kernel

namespace BCMacdonald.Kernel
open PowerSeries
noncomputable section

variable {K : Type*} [Field K] {n m : ℕ} {q : K}

def baseWeight (q : K) (χ : Character n K) (c : ℤ) (m : ℕ) :=
  ∏ i : SD3.Fixed.Slot n m, (1 - χ.site q c i)

theorem split_integrand (hq : UnitsAt q) (χ : Character n K) (c : ℤ) (m : ℕ) :
    χ.integrand q c m = C (baseWeight q χ c m) * rootProduct q (q^m) χ c := by
  unfold Character.integrand slot
  rw [Finset.prod_mul_distrib, baseWeight, map_prod, root_specialize hq]
  congr 1
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro l _
  exact Fin.prod_univ_eq_prod_range (fun j => geom (q^j * χ.val (SD3.root c l))) m

theorem before_constant_term [CharZero K] (hq : UnitsAt q) (hm : 0 < m)
    (χ : Character n K) :
    (C (baseWeight q χ 1 m) * strict q (q^m) (1 :: χ.torus) =
      (phi q (q^m) 1)^n * χ.integrand q 1 m) ∧
    (C (baseWeight q χ 2 m) * weak q (q^m) χ.torus =
      (phi q (q^m) 1)^n * χ.integrand q 2 m) := by
  rw [strict_B hq (hq.power hm), weak_C hq (hq.power hm),
    split_integrand hq χ 1, split_integrand hq χ 2]
  exact ⟨mul_left_comm _ _ _, mul_left_comm _ _ _⟩

namespace Formal
open SD3 SD3.Graded

end Formal
end
end BCMacdonald.Kernel

/-! Lift the full weighted letter products at t=q^m to the Laurent
polynomial ring before taking any constant term. The grading of these
series is v. The exponent in the middle slot of each atom is zero. -/
namespace BCMacdonald.Kernel.Formal
open SD3.Graded PowerSeries
noncomputable section

def rootLift (n : ℕ) (c : ℤ) (m : ℕ) : PowerSeries (Poly n) :=
  mk (slice n c m)

def geometricLift (n j : ℕ) : PowerSeries (Poly n) :=
  mk fun d => atom (((j*d : ℕ) : ℤ),0,0) 1

def commonLift (n m : ℕ) : PowerSeries (Poly n) :=
  (∏ j ∈ Finset.range m, geometricLift n j)^n

def letterLift (n : ℕ) (c : ℤ) (m : ℕ) :=
  commonLift n m * rootLift n c m

theorem map_rootLift (n : ℕ) (c : ℤ) (m : ℕ) :
    PowerSeries.map embed (rootLift n c m) = (torus n).integrand (Q n) c m := by
  apply PowerSeries.ext
  intro b
  rw [coeff_map, rootLift, coeff_mk, coeff_integrand]

theorem map_geometricLift (n j : ℕ) :
    PowerSeries.map embed (geometricLift n j) = geom ((Q n)^j * 1) := by
  apply PowerSeries.ext
  intro d
  rw [coeff_map, geometricLift, coeff_mk, mul_one, geom, coeff_mk, ← pow_mul, q_pow]

theorem map_commonLift (n m : ℕ) :
    PowerSeries.map embed (commonLift n m) = (phi (Q n) ((Q n)^m) 1)^n := by
  rw [commonLift, map_pow, map_prod, phi_specialize (q_units n), finiteGeom]
  simp_rw [map_geometricLift]

theorem constant_commonLift (n m : ℕ) : constantCoeff (commonLift n m) = 1 := by
  apply injective
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_map, map_commonLift,
      coeff_zero_eq_constantCoeff_apply, map_pow, phi_constant, one_pow, map_one]

/-- These are the numerators of the two averages in (3) before CT. -/
def weightedB (n m : ℕ) : PowerSeries (K n) :=
  C (baseWeight (Q n) (torus n) 1 m) *
    strict (Q n) ((Q n)^m) (1 :: (torus n).torus)

def weightedC (n m : ℕ) : PowerSeries (K n) :=
  C (baseWeight (Q n) (torus n) 2 m) *
    weak (Q n) ((Q n)^m) (torus n).torus

theorem map_letterLift (n m : ℕ) (hm : 0 < m) :
    PowerSeries.map embed (letterLift n 1 m) = weightedB n m ∧
    PowerSeries.map embed (letterLift n 2 m) = weightedC n m := by
  letI : CharZero (K n) := char_zero n
  obtain ⟨hb, hc⟩ := before_constant_term (q_units n) hm (torus n)
  simp only [letterLift, map_mul, map_commonLift, map_rootLift, weightedB, weightedC,
    hb, hc, and_self]

end
end BCMacdonald.Kernel.Formal

namespace BCMacdonald.Kernel.Formal

open SD3 SD3.Graded PowerSeries
noncomputable section

variable {n : ℕ}

def project : Poly n →+ PowerSeries ℤ where
  toFun f := PowerSeries.mk (fun N => readCT N 0 f)
  map_zero' := by ext N; rfl
  map_add' f g := by ext N; rfl

theorem coeff_project (f : Poly n) (N : ℕ) :
    coeff N (project f) = readCT N 0 f := by
  simp [project]

theorem project_atom (r : ℕ) (w : Weight n) (a : ℤ) :
    project (atom ((r : ℤ), 0, w) a) =
      if w = 0 then C a * X^r else 0 := by
  by_cases hw : w = 0
  · subst w
    ext N
    rw [coeff_project, readCT_atom]
    simp only [if_true]
    rw [PowerSeries.coeff_C_mul_X_pow]
    simp [eq_comm]
  · ext N
    rw [coeff_project, readCT_atom]
    simp [hw]

theorem project_one (n : ℕ) : project (1 : Poly n) = 1 := by
  simpa [atom] using (project_atom (n := n) 0 (0 : Weight n) 1)

theorem project_atom_mul (r s : ℕ) (w : Weight n) (a b : ℤ) :
    project (atom ((r : ℤ), 0, 0) a * atom ((s : ℤ), 0, w) b) =
      project (atom ((r : ℤ), 0, (0 : Weight n)) a) *
        project (atom ((s : ℤ), 0, w) b) := by
  rw [atom_mul]
  simp only [Prod.mk_add_mk, add_zero, zero_add, ← Nat.cast_add, project_atom]
  by_cases hw : w = 0
  · subst w
    simp [pow_add, map_mul, mul_assoc, mul_left_comm]
  · simp [hw]

end
end BCMacdonald.Kernel.Formal

namespace BCMacdonald.Kernel.Formal
open SD3 SD3.Graded PowerSeries

noncomputable section

variable {n : ℕ}

inductive QScalar : Poly n → Prop
  | zero : QScalar 0
  | mono (r : ℕ) (a : ℤ) : QScalar (atom ((r : ℤ), 0, 0) a)
  | add {f g : Poly n} : QScalar f → QScalar g → QScalar (f+g)

theorem qScalar_mul {f g : Poly n} (hf : QScalar f) (hg : QScalar g) :
    QScalar (f*g) := by
  induction hf with
  | zero => simpa using QScalar.zero
  | @mono r a =>
      induction hg with
      | zero => simpa using QScalar.zero
      | @mono s b =>
          rw [atom_mul]
          simpa using QScalar.mono (r+s) (a*b)
      | add hg₁ hg₂ ih₁ ih₂ =>
          rw [mul_add]
          exact QScalar.add ih₁ ih₂
  | @add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
      rw [add_mul]
      exact QScalar.add ih₁ ih₂

theorem qScalar_sum {ι : Type*} (s : Finset ι) (f : ι → Poly n)
    (h : ∀ i ∈ s, QScalar (f i)) : QScalar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QScalar.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact QScalar.add (h a (Finset.mem_insert_self ..))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

def ScalarSeries (F : PowerSeries (Poly n)) : Prop := ∀ i, QScalar (coeff i F)

theorem scalarSeries_one : ScalarSeries (1 : PowerSeries (Poly n)) := by
  intro i
  rw [coeff_one]
  by_cases hi : i = 0
  · subst i
    simpa [atom] using QScalar.mono 0 1
  · simpa [hi] using QScalar.zero

theorem scalarSeries_mul {F G : PowerSeries (Poly n)} (hF : ScalarSeries F)
    (hG : ScalarSeries G) : ScalarSeries (F*G) := by
  intro i
  rw [coeff_mul]
  apply qScalar_sum
  intro p hp
  exact qScalar_mul (hF p.1) (hG p.2)

theorem scalarSeries_pow {F : PowerSeries (Poly n)} (h : ScalarSeries F) (k : ℕ) :
    ScalarSeries (F^k) := by
  induction k with
  | zero => simpa using scalarSeries_one
  | succ k ih =>
      rw [pow_succ]
      exact scalarSeries_mul ih h

theorem scalarSeries_prod {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries (Poly n)) (h : ∀ i ∈ s, ScalarSeries (F i)) :
    ScalarSeries (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scalarSeries_one
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact scalarSeries_mul (h a (Finset.mem_insert_self ..))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end
end BCMacdonald.Kernel.Formal

/-! A scalar in q and v may be pulled outside the torus constant
term on the finite slices. Only nonnegative powers of q occur on both
sides of this product. No projection of general fractions is used. -/
namespace BCMacdonald.Kernel.Formal
open SD3.Graded PowerSeries
noncomputable section

variable {n : ℕ}

theorem project_scalar_atom {f : Poly n} (hf : QScalar f)
    (s : ℕ) (w : SD3.Weight n) (b : ℤ) :
    project (f * atom ((s : ℤ),0,w) b) =
      project f * project (atom ((s : ℤ),0,w) b) := by
  induction hf with
  | zero => simp
  | mono r a => exact project_atom_mul r s w a b
  | add _ _ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]

theorem project_scalar_slice {f : Poly n} (hf : QScalar f)
    (c : ℤ) (m b : ℕ) :
    project (f * slice n c m b) = project f * project (slice n c m b) := by
  rw [slice, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split
  · exact project_scalar_atom hf _ _ _
  · simp

theorem scalar_commonLift (n m : ℕ) : ScalarSeries (commonLift n m) := by
  apply scalarSeries_pow
  apply scalarSeries_prod
  intro j _ d
  rw [geometricLift, coeff_mk]
  exact QScalar.mono (j*d) 1

/-- The outer degree is v and the inner degree is q. -/
abbrev QV := PowerSeries (PowerSeries ℤ)

def ct (F : PowerSeries (Poly n)) : QV :=
  mk fun b => project (coeff b F)

theorem coeff_ct (F : PowerSeries (Poly n)) (b : ℕ) :
    coeff b (ct F) = project (coeff b F) := coeff_mk _ _

theorem ct_scalar_root {F : PowerSeries (Poly n)} (hF : ScalarSeries F)
    (c : ℤ) (m : ℕ) :
    ct (F * rootLift n c m) = ct F * ct (rootLift n c m) := by
  apply PowerSeries.ext
  intro b
  rw [coeff_ct, coeff_mul, map_sum, coeff_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_ct, coeff_ct, rootLift, coeff_mk]
  exact project_scalar_slice (hF p.1) c m p.2

theorem ct_letters (n : ℕ) (c : ℤ) (m : ℕ) :
    ct (letterLift n c m) = ct (commonLift n m) * ct (rootLift n c m) :=
  ct_scalar_root (scalar_commonLift n m) c m

theorem constant_ct_common (n m : ℕ) :
    constantCoeff (ct (commonLift n m)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ct, coeff_zero_eq_constantCoeff_apply,
    constant_commonLift, project_one]

theorem coeff_ct_root (n : ℕ) (c : ℤ) (m b N : ℕ) :
    coeff N (coeff b (ct (rootLift n c m))) = SD3.Fixed.coeff n c m N b := by
  rw [coeff_ct, coeff_project, rootLift, coeff_mk, read_slice]

/-- A witness lifts *all* the coefficients to finite Laurent polynomials
before taking the torus constant term. -/
def IsCT (L : PowerSeries (K n)) (A : QV) : Prop :=
  ∃ F : PowerSeries (Poly n), PowerSeries.map embed F = L ∧ ct F = A

theorem isCT_unique {L : PowerSeries (K n)} {A B : QV}
    (hA : IsCT L A) (hB : IsCT L B) : A = B := by
  obtain ⟨F, hF, rfl⟩ := hA
  obtain ⟨G, hG, rfl⟩ := hB
  exact congrArg ct (PowerSeries.map_injective embed injective (hF.trans hG.symm))

theorem isCT_letters (n m : ℕ) (hm : 0 < m) :
    IsCT (weightedB n m) (ct (letterLift n 1 m)) ∧
    IsCT (weightedC n m) (ct (letterLift n 2 m)) := by
  obtain ⟨hb, hc⟩ := map_letterLift n m hm
  exact ⟨⟨_, hb, rfl⟩, ⟨_, hc, rfl⟩⟩

end
end BCMacdonald.Kernel.Formal

namespace BCMacdonald.Kernel.Formal

open PowerSeries
noncomputable section

theorem coeff_cross (A B : PowerSeries (PowerSeries ℤ)) (b N : ℕ) :
    coeff N (coeff b (C (constantCoeff A) * B)) =
      SD3.convolve (fun i => coeff i (coeff 0 A)) (fun i => coeff i (coeff b B)) N := by
  rw [coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold SD3.convolve
  apply Finset.sum_congr rfl
  intro i hi
  rw [← coeff_zero_eq_constantCoeff_apply A]

end
end BCMacdonald.Kernel.Formal

namespace BCMacdonald.Kernel.Formal
open PowerSeries
noncomputable section

/-- Equality after normalization by the v-constant coefficients. -/
def Cross (A B : QV) : Prop :=
  C (constantCoeff A) * B = C (constantCoeff B) * A

/-- Existence and comparison of the two CTs of the actual weighted
letter products at every positive level. -/
def LetterAverages (n : ℕ) : Prop := ∀ m : ℕ, 0 < m →
  ∃ A B : QV, IsCT (weightedB n m) A ∧ IsCT (weightedC n m) B ∧ Cross A B

theorem cross_cancel {D : QV} (hD : constantCoeff D = 1) (A B : QV) :
    Cross (D * A) (D * B) ↔ Cross A B := by
  have hu : IsUnit D := isUnit_iff_constantCoeff.mpr (hD.symm ▸ isUnit_one)
  unfold Cross
  simp only [map_mul constantCoeff, hD, one_mul]
  rw [mul_left_comm _ D B, mul_left_comm _ D A, hu.mul_right_inj]

theorem cross_letters_iff (n m : ℕ) :
    Cross (ct (letterLift n 1 m)) (ct (letterLift n 2 m)) ↔
      Cross (ct (rootLift n 1 m)) (ct (rootLift n 2 m)) := by
  rw [ct_letters, ct_letters, cross_cancel (constant_ct_common n m)]

theorem cross_roots_iff (n m : ℕ) :
    Cross (ct (rootLift n 1 m)) (ct (rootLift n 2 m)) ↔
      ∀ b N, SD3.convolve (level n 1 m 0) (level n 2 m b) N =
        SD3.convolve (level n 2 m 0) (level n 1 m b) N := by
  unfold Cross level
  constructor
  · intro h b N
    have e := congrArg (fun F : QV => coeff N (coeff b F)) h
    simpa only [coeff_cross, coeff_ct_root] using e
  · intro h
    apply PowerSeries.ext
    intro b
    apply PowerSeries.ext
    intro N
    simpa only [coeff_cross, coeff_ct_root] using h b N

theorem letterAverages_iff_normalized (n : ℕ) :
    LetterAverages n ↔ Normalized n := by
  constructor
  · intro h m hm
    obtain ⟨A, B, hA, hB, hab⟩ := h m hm
    obtain ⟨hb, hc⟩ := isCT_letters n m hm
    rw [isCT_unique hA hb, isCT_unique hB hc] at hab
    exact (cross_roots_iff n m).mp ((cross_letters_iff n m).mp hab)
  · intro h m hm
    obtain ⟨hb, hc⟩ := isCT_letters n m hm
    exact ⟨_, _, hb, hc, (cross_letters_iff n m).mpr ((cross_roots_iff n m).mpr (h m hm))⟩

theorem letterAverages_iff_duality (n : ℕ)
    (he : level n 1 1 0 0 = level n 2 1 0 0)
    (hne : level n 1 1 0 0 ≠ 0) : LetterAverages n ↔ SD3.Duality n :=
  (letterAverages_iff_normalized n).trans
    ⟨duality_of_normalized n he hne, normalized_of_duality n⟩

end
end BCMacdonald.Kernel.Formal
