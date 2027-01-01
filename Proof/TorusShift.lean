import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Derivative
import Proof.Specialization
import Proof.WardIdentities

namespace BCMacdonald.Ward
open SD3 SD3.Graded
noncomputable section
variable {n : ℕ}

def offset (L : Weight n →+ ℤ) (w : Weight n) := (-L w).toNat

def modified (c : ℤ) (m : ℕ) (L : Weight n →+ ℤ) :=
  ∏ l : Label n, segment (SD3.root c l) (offset L (SD3.root c l)) m

def edge (c : ℤ) (a : ℕ) (L : Weight n →+ ℤ) :=
  ∏ l : Label n, segment (SD3.root c l) a (offset L (SD3.root c l))

theorem segment_slide (w : Weight n) (d m : ℕ) :
    segment w d m * segment w 0 d = segment w 0 m * segment w m d := by
  simpa only [segment, zero_add] using range_swap (factor w) m d

/-- This records the boundary factors without dividing in the Laurent ring. -/
theorem modified_clear (c : ℤ) (m : ℕ) (L : Weight n →+ ℤ) :
    modified c m L * edge c 0 L = base n c m * edge c m L := by
  rw [modified, edge, base, edge, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => segment_slide _ _ _

def twist (L : Weight n →+ ℤ) : Poly n →+* Poly n :=
  (reflect n).comp (shift L)

theorem read_twist (L : Weight n →+ ℤ) (k b : ℤ) (f : Poly n) :
    readCT k b (twist L f) = readCT k b f := by
  rw [twist, RingHom.comp_apply, read_reflect, read_shift]

theorem twist_atom (L : Weight n →+ ℤ) (k b : ℤ) (w : Weight n) (a : ℤ) :
    twist L (atom (k,b,w) a) = atom (k+L w,b,-w) a := by
  rw [twist, RingHom.comp_apply, shift_atom, reflect_atom]

theorem twist_segment (L : Weight n →+ ℤ) (w : Weight n) (m : ℕ) :
    twist L (segment w (offset L w) m) = segment (-w) (offset L (-w)) m := by
  rw [segment, segment, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  have e : ((offset L w + j : ℕ) : ℤ) + L w = ((offset L (-w) + j : ℕ) : ℤ) := by
    simp only [offset, map_neg]
    omega
  rw [factor, map_sub, map_one, twist_atom, e, factor]

theorem twist_modified (c : ℤ) (m : ℕ) (L : Weight n →+ ℤ) :
    twist L (modified c m L) = modified c m L := by
  let f := fun l : Label n => segment (SD3.root c l) (offset L (SD3.root c l)) m
  rw [modified, map_prod]
  refine Eq.trans ?_ (Equiv.prod_comp (flipLabel n) f)
  apply Finset.prod_congr rfl
  intro l _
  dsimp only [f]
  rw [twist_segment, root_flip]

theorem ct_invariant (c : ℤ) (m : ℕ) (L : Weight n →+ ℤ) (k b : ℤ) (f : Poly n) :
    readCT k b (modified c m L * twist L f) = readCT k b (modified c m L * f) := by
  have e := read_twist L k b (modified c m L * f)
  rwa [map_mul, twist_modified] at e

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3 SD3.Graded Kernel.Formal
noncomputable section
variable {n : ℕ}

def dir (i : Fin n × Bool) : Weight n →+ ℤ where
  toFun w := (if i.2 then 1 else -1) * w i.1
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

def letterPoly (i : Fin n × Bool) : Poly n := atom (0,0,signedUnit i.1 i.2) 1

theorem embed_letter (i : Fin n × Bool) : embed (letterPoly i) = coords n i := rfl

theorem dir_self (i : Fin n × Bool) : dir i (signedUnit i.1 i.2) = 1 := by
  obtain ⟨i,b⟩ := i
  cases b <;> simp [dir,signedUnit]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3

variable {n : ℕ}

theorem incident_singles {M : Type*} [CommMonoid M] (c : ℤ) (hc : 0 ≤ c)
    (i : Fin n × Bool) (f : Weight n → M)
    (hf : ∀ w, 0 ≤ dir i w → f w = 1) :
    (∏ i' : Fin n × Bool, f (SD3.root c (.inl i'))) =
      f (fun k => c * signedUnit i.1 (!i.2) k) := by
  classical
  obtain ⟨k,b⟩ := i
  rw [Fintype.prod_prod_type, Finset.prod_eq_single_of_mem k (Finset.mem_univ _)]
  · cases b <;> simp [SD3.root, hf, dir, signedUnit, hc]
  · intro j hj hji
    have hzero (s : Bool) : f (SD3.root c (.inl (j,s))) = 1 := by
      apply hf
      simp [dir, SD3.root, signedUnit, Ne.symm hji]
    simp [hzero]

theorem incident_pair {M : Type*} [CommMonoid M] (i : Fin n × Bool)
    (f : Weight n → M) (hf : ∀ w, 0 ≤ dir i w → f w = 1)
    (p : PairIndex n) :
    (∏ b : Bool, ∏ d : Bool,
      f (signedUnit p.1.1 b + signedUnit p.1.2 d)) =
      (if p.1.1 = i.1 then
        ∏ b : Bool, f (signedUnit i.1 (!i.2) + signedUnit p.1.2 b) else 1) *
      (if p.1.2 = i.1 then
        ∏ b : Bool, f (signedUnit i.1 (!i.2) + signedUnit p.1.1 b) else 1) := by
  classical
  obtain ⟨k,s⟩ := i
  by_cases hL : p.1.1 = k
  · have hR : p.1.2 ≠ k := by
      intro h
      exact (ne_of_lt p.2) (hL.trans h.symm)
    have hneq : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have hpos (d : Bool) : f (signedUnit k s + signedUnit p.1.2 d) = 1 := by
      apply hf
      cases s <;> simp [dir, signedUnit, hL.symm, hneq]
    cases s <;> simp [hL, hR, hpos]
  · by_cases hR : p.1.2 = k
    · have hneq : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      have hpos (b : Bool) : f (signedUnit p.1.1 b + signedUnit k s) = 1 := by
        apply hf
        cases s <;> simp [dir, signedUnit, Ne.symm hL]
      cases s <;> simp [hL, hR, hpos] <;> simp only [add_comm]
    · have hzero (b d : Bool) :
          f (signedUnit p.1.1 b + signedUnit p.1.2 d) = 1 := by
        apply hf
        simp [dir, signedUnit, Ne.symm hL, Ne.symm hR]
      simp [hL, hR, hzero]

end BCMacdonald.Ward

/-! The boundary factors of the finite shift. A nonempty string has
strictly negative directional weight, hence none of its factors vanish. -/
namespace BCMacdonald.Ward
open SD3 SD3.Graded Kernel.Formal Finset
noncomputable section
variable {n : ℕ}

def boundary (i : Fin n × Bool) (m : ℕ) (w : Weight n) : K n :=
  embed (segment w m (offset (dir i) w)) / embed (segment w 0 (offset (dir i) w))

theorem boundary_pos (i : Fin n × Bool) (m : ℕ) (w : Weight n) (hw : 0 ≤ dir i w) :
    boundary i m w = 1 := by
  have he : offset (dir i) w = 0 := by unfold offset; omega
  simp [boundary, he, segment]

theorem edge_ne_zero (c : ℤ) (i : Fin n × Bool) :
    embed (edge c 0 (dir i)) ≠ 0 := by
  rw [edge, map_prod]
  refine prod_ne_zero_iff.mpr fun l _ => ?_
  rw [segment, map_prod]
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  rw [factor, map_sub, map_one]
  intro hz
  have e := atom_inj (u := (0,0,(0 : Weight n))) (v := ((↑(0+j : ℕ)),0,SD3.root c l))
    ((map_one embed).trans (sub_eq_zero.mp hz))
  have he : (0 : Weight n) = SD3.root c l := congrArg (fun p : Power n => p.2.2) e
  simp [offset, ← he] at hj

theorem modified_boundary (c : ℤ) (i : Fin n × Bool) (m : ℕ) :
    embed (modified c m (dir i)) =
      embed (base n c m) * ∏ l : Label n, boundary i m (SD3.root c l) := by
  unfold boundary
  rw [prod_div_distrib, ← map_prod, ← map_prod, ← mul_div_assoc]
  apply (eq_div_iff (edge_ne_zero c i)).mpr
  rw [← map_mul, ← map_mul]
  exact congrArg embed (modified_clear c m (dir i))

private theorem ratio {F : Type*} [Field F] (a b t : F) (ha : a ≠ 0) :
    (1-t*(a⁻¹*b))/(1-a⁻¹*b) = (a-t*b)/(a-b) := by
  rw [← mul_div_mul_left _ _ ha, mul_sub, mul_sub, mul_one, mul_left_comm a t,
    ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha, one_mul]

theorem opp_inverse (i : Fin n × Bool) :
    (torus n).val (signedUnit i.1 (!i.2)) = (coords n i)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  obtain ⟨k,b⟩ := i
  cases b
  · exact (mul_comm _ _).trans ((torus n).inverse_pair k)
  · exact (torus n).inverse_pair k

theorem coords_ne (i : Fin n × Bool) : coords n i ≠ 0 :=
  pair_ne_zero (coords n) (torus n).inverse_pair i

theorem coords_square (i : Fin n × Bool) : coords n i ^ 2 ≠ 1 := by
  intro h
  have he : coords n (i.1,!i.2) = coords n i := by
    exact (opp_inverse i).trans (inv_eq_of_mul_eq_one_right (by rw [← pow_two, h]))
  have hi := congrArg Prod.snd (coords_inj n he)
  cases i with | mk k b => cases b <;> simp at hi

private theorem dir_opp (i : Fin n × Bool) :
    dir i (signedUnit i.1 (!i.2)) = -1 := by
  obtain ⟨i,b⟩ := i
  cases b <;> simp [dir,signedUnit]

private theorem boundary_one (i : Fin n × Bool) (m : ℕ) (w : Weight n)
    (hw : dir i w = -1) (b : K n) (hb : (torus n).val w = (coords n i)⁻¹*b) :
    boundary i m w = (coords n i - Q n^m*b)/(coords n i - b) := by
  have he : offset (dir i) w = 1 := by simp [offset,hw]
  simp only [boundary, he, segment, prod_range_one, add_zero, embed_factor, hb,
    pow_zero, one_mul, ratio _ _ _ (coords_ne i)]

theorem boundary_pair (i : Fin n × Bool) (m : ℕ) (j : Fin n) (hj : j ≠ i.1) (b : Bool) :
    boundary i m (signedUnit i.1 (!i.2) + signedUnit j b) =
      (coords n i-Q n^m*coords n (j,b))/(coords n i-coords n (j,b)) := by
  apply boundary_one
  · rw [map_add, dir_opp]
    simp [dir, signedUnit, Ne.symm hj]
  · rw [(torus n).add, opp_inverse]; rfl

theorem boundary_B (i : Fin n × Bool) (m : ℕ) :
    boundary i m (fun k => (1 : ℤ)*signedUnit i.1 (!i.2) k) =
      (coords n i-Q n^m)/(coords n i-1) := by
  simpa only [one_mul,mul_one] using boundary_one i m _ (dir_opp i) 1
    (by rw [opp_inverse, mul_one])

theorem boundary_C (i : Fin n × Bool) (m : ℕ) :
    boundary i m (fun k => (2 : ℤ)*signedUnit i.1 (!i.2) k) =
      (coords n i^2-Q n^m)/(coords n i^2-1) *
        ((coords n i^2-Q n*Q n^m)/(coords n i^2-Q n)) := by
  let w := signedUnit i.1 (!i.2)
  have he : (fun k => (2 : ℤ)*signedUnit i.1 (!i.2) k) = w+w := by
    funext k
    exact two_mul _
  have ho : offset (dir i) (w+w) = 2 := by
    simp [offset, map_add, w, dir_opp]
  have hv : (torus n).val (w+w) = (coords n i^2)⁻¹ := by
    rw [(torus n).add, ← pow_two, show (torus n).val w = (coords n i)⁻¹ from opp_inverse i, inv_pow]
  rw [he, boundary, ho]
  simp only [segment, prod_range_succ, prod_range_zero, one_mul, add_zero, zero_add,
    map_mul, embed_factor, hv, pow_zero, pow_succ (Q n) m, pow_one]
  rw [← div_mul_div_comm]
  congr 1
  · simpa only [mul_one] using ratio (coords n i^2) 1 (Q n^m) (pow_ne_zero _ (coords_ne i))
  · convert ratio (coords n i^2) (Q n) (Q n^m) (pow_ne_zero _ (coords_ne i)) using 1 <;> ring

end
end BCMacdonald.Ward

/-! The finite products of the shift have exactly the rational multipliers
used in the symmetrization. For C we clear the second single-root factor
against the linear shift test. -/
namespace BCMacdonald.Ward
open SD3 SD3.Graded Kernel.Formal Finset
noncomputable section
variable {n : ℕ}

theorem incident_product {M : Type*} [CommMonoid M] (c : ℤ) (hc : 0 ≤ c)
    (i : Fin n × Bool) (f : Weight n → M) (hf : ∀ w, 0 ≤ dir i w → f w = 1) :
    (∏ l : Label n, f (SD3.root c l)) =
      f (fun k => c * signedUnit i.1 (!i.2) k) *
        ∏ j ∈ univ.erase i.1, ∏ b : Bool, f (signedUnit i.1 (!i.2) + signedUnit j b) := by
  rw [Fintype.prod_sum_type, incident_singles c hc i f hf, Fintype.prod_prod_type]
  congr 1
  refine Eq.trans ?_ (incident_reindex i.1
    (fun j => ∏ b : Bool, f (signedUnit i.1 (!i.2) + signedUnit j b)))
  refine prod_congr rfl fun p _ => ?_
  rw [Fintype.prod_prod_type]
  exact incident_pair i f hf p

theorem modified_edges (c : ℤ) (hc : 0 ≤ c) (i : Fin n × Bool) (m : ℕ) :
    embed (modified c m (dir i)) =
      embed (base n c m) * (boundary i m (fun k => c * signedUnit i.1 (!i.2) k) *
        pairEdges (coords n) (Q n ^ m) i) := by
  rw [modified_boundary, incident_product c hc i _ (boundary_pos i m), pairEdges]
  congr 2
  refine prod_congr rfl fun j hj => prod_congr rfl fun b _ => ?_
  exact boundary_pair i m j (mem_erase.mp hj).1 b

theorem modified_B (i : Fin n × Bool) (m : ℕ) (hm : 0 < m) :
    embed (modified 1 m (dir i)) =
      embed (base n 1 m) * shortWeight (coords n) (Q n ^ m) i := by
  rw [modified_edges 1 (by decide), boundary_B, short_edges _ _ (torus n).inverse_pair i
    (coords_square i) (coords_sq_ne i m hm)]

theorem modified_C (i : Fin n × Bool) (m : ℕ) :
    embed (modified 2 m (dir i)) * (coords n i - Q n*(coords n i)⁻¹) =
      embed (base n 2 m) * ((coords n i - Q n * Q n^m * (coords n i)⁻¹) *
        weight univ (coords n) (Q n ^ m) i) := by
  have hq : coords n i ^ 2 ≠ Q n := by simpa using coords_sq_ne i 1 Nat.one_pos
  rw [modified_edges 2 (by decide), boundary_C, mul_assoc,
    ← long_edges (coords n) _ _ (torus n).inverse_pair i hq]
  ac_rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward

open SD3 SD3.Graded Kernel.Formal
noncomputable section
variable {n : ℕ}

theorem twist_letter_other (i : Fin n × Bool) (j : Fin n)
    (hji : j ≠ i.1) (s : Bool) :
    twist (dir i) (letterPoly (j, s)) = letterPoly (j, !s) := by
  rw [letterPoly, twist_atom]
  have hdir : dir i (signedUnit j s) = 0 := by
    have hij : i.1 ≠ j := Ne.symm hji
    simp [dir, signedUnit, hij]
  rw [hdir]
  have hneg : -signedUnit j s = signedUnit j (!s) := by
    funext k
    cases s <;> by_cases hk : k = j <;> simp [signedUnit, hk]
  rw [hneg]
  simp [letterPoly]

theorem twist_letter (i : Fin n × Bool) :
    embed (twist (dir i) (letterPoly i)) = Q n * (coords n i)⁻¹ := by
  rw [letterPoly, twist_atom, dir_self]
  have hneg : -signedUnit i.1 i.2 = signedUnit i.1 (!i.2) := by
    funext k
    cases i.2 <;> by_cases hk : k = i.1 <;> simp [signedUnit, hk]
  rw [hneg]
  have he : embed (atom ((1, 0, signedUnit i.1 (!i.2)) : Power n) 1) =
      Q n * coords n (i.1, !i.2) := by
    rw [Q, coords, Kernel.Formal.torus, Kernel.Character.signed]
    rw [← map_mul, atom_mul]
    simp [atom]
  simp only [zero_add] at he ⊢
  rw [he]
  have ho : coords n (i.1, !i.2) = (coords n i)⁻¹ := by
    change (torus n).signed i.1 (!i.2) = _
    exact opp_inverse i
  rw [ho]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3 SD3.Graded Kernel.Formal PowerSeries

noncomputable section

variable {n : ℕ}

theorem project_base_shift (c : ℤ) (m r : ℕ) (w : Weight n) :
    project (atom ((r : ℤ),0,0) 1 * (base n c m * atom (0,0,w) 1)) =
      X^r * project (base n c m * atom (0,0,w) 1) := by
  rw [base_slice, slice, Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  split
  · rename_i hbox
    have hterm : atom (Fixed.qDeg y,0,Fixed.weight c y) ((-1 : ℤ)^Fixed.bits y) *
        atom (0,0,w) 1 =
          atom (Fixed.qDeg y,0,Fixed.weight c y + w) ((-1 : ℤ)^Fixed.bits y) := by
      rw [atom_mul]
      simp [Prod.mk_add_mk]
    rw [hterm]
    rw [project_atom_mul, project_atom]
    simp
  · simp

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3.Graded Kernel Kernel.Formal PowerSeries
noncomputable section

theorem embed_baseWeight (n : ℕ) (c : ℤ) (m : ℕ) :
    embed (base n c m) = baseWeight (Q n) (torus n) c m := by
  rw [base_slice, ← coeff_integrand, coeff_zero_eq_constantCoeff_apply,
    Character.integrand, map_prod, baseWeight]
  simp only [slot, map_mul, constantCoeff_C, geom, constantCoeff_mk, pow_zero, mul_one]

theorem ct_mass (n m : ℕ) (c : ℤ) :
    constantCoeff (ct (letterLift n c m)) = project (base n c m) := by
  rw [ct_letters, map_mul, constant_ct_common, one_mul, ← coeff_zero_eq_constantCoeff_apply,
    coeff_ct, rootLift, coeff_mk, base_slice]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3 SD3.Graded Kernel.Formal
noncomputable section

theorem project_difference {n : ℕ} (c : ℤ) (m : ℕ) (L : Weight n →+ ℤ) (f : Poly n) :
    project (modified c m L * (f - twist L f)) = 0 := by
  apply PowerSeries.ext
  intro k
  rw [coeff_project, mul_sub, map_sub, ct_invariant, sub_self, map_zero]

namespace One

end One
end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3.Graded Kernel.Formal PowerSeries
noncomputable section

variable {n : ℕ}

def qAtom (n j : ℕ) : Poly n := atom (j,0,0) 1

def Tracks (x : K n) (y : PowerSeries ℤ) : Prop :=
  ∃ P : Poly n, embed P = x ∧ ∀ j, project (qAtom n j * P) = X^j * y

def Vanishes (x : K n) : Prop :=
  Tracks x 0

def Scales (x : K n) (y : PowerSeries ℤ) : Prop :=
  ∀ ⦃u : K n⦄ ⦃v : PowerSeries ℤ⦄, Tracks u v → Tracks (x*u) (y*v)

variable {x x' : K n} {y y' : PowerSeries ℤ}

theorem Tracks.zero_of (h : Tracks x y) (hz : Vanishes x) : y = 0 := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨R,hR,hr⟩ := hz
  have he := injective (hP.trans hR.symm)
  have e := h 0
  rw [he, hr, mul_zero, pow_zero, one_mul] at e
  exact e.symm

theorem Tracks.add (h : Tracks x y) (h' : Tracks x' y') : Tracks (x+x') (y+y') := by
  obtain ⟨P,rfl,hP⟩ := h
  obtain ⟨R,rfl,hR⟩ := h'
  refine ⟨P+R, map_add _ _ _, fun j => ?_⟩
  rw [mul_add, map_add, hP, hR, mul_add]

theorem Tracks.sub (h : Tracks x y) (h' : Tracks x' y') : Tracks (x-x') (y-y') := by
  obtain ⟨P,rfl,hP⟩ := h
  obtain ⟨R,rfl,hR⟩ := h'
  refine ⟨P-R, map_sub _ _ _, fun j => ?_⟩
  rw [mul_sub, map_sub, hP, hR, mul_sub]

theorem Scales.one : Scales (1 : K n) 1 := by
  intro u v h
  simpa only [one_mul] using h

theorem Scales.add (h : Scales x y) (h' : Scales x' y') : Scales (x+x') (y+y') := by
  intro u v ht
  rw [add_mul, add_mul]
  exact (h ht).add (h' ht)

theorem Scales.sub (h : Scales x y) (h' : Scales x' y') : Scales (x-x') (y-y') := by
  intro u v ht
  rw [sub_mul, sub_mul]
  exact (h ht).sub (h' ht)

theorem Scales.mul (h : Scales x y) (h' : Scales x' y') : Scales (x*x') (y*y') := by
  intro u v ht
  rw [mul_assoc, mul_assoc]
  exact h (h' ht)

theorem Scales.pow (h : Scales x y) (r : ℕ) : Scales (x^r) (y^r) := by
  induction r with
  | zero => rw [pow_zero,pow_zero]; exact Scales.one
  | succ r ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem scales_Q (n : ℕ) : Scales (Q n) X := by
  rintro u v ⟨P,rfl,hP⟩
  refine ⟨qAtom n 1 * P, ?_, fun j => ?_⟩
  · rw [map_mul]; rfl
  · have hq : qAtom n j * qAtom n 1 = qAtom n (j+1) := by
      apply injective
      unfold qAtom
      rw [map_mul, ← q_pow, ← q_pow, ← q_pow, pow_succ (Q n) j, pow_one]
    rw [← mul_assoc, hq, hP, pow_succ, mul_assoc]

theorem tracks_base (n : ℕ) (c : ℤ) (m : ℕ) :
    Tracks (embed (base n c m)) (project (base n c m)) := by
  refine ⟨_,rfl,fun j => ?_⟩
  have h := project_base_shift c m j (0 : SD3.Weight n)
  rw [show atom (0,0,(0 : SD3.Weight n)) 1 = 1 from rfl, mul_one] at h
  exact h

theorem vanishes_test (c : ℤ) (m : ℕ) (f : Fin n × Bool → Poly n) (x : K n)
    (he : (∑ i, embed (modified c m (dir i)) *
      (embed (f i) - embed (twist (dir i) (f i)))) = x) : Vanishes x := by
  refine ⟨∑ i, modified c m (dir i) * (f i - twist (dir i) (f i)), ?_, ?_⟩
  · simpa only [map_sum,map_mul,map_sub] using he
  · intro j
    rw [Finset.mul_sum, map_sum, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hq : twist (dir i) (qAtom n j) = qAtom n j := by
      rw [qAtom, twist_atom, map_zero, add_zero, neg_zero]
    have h := project_difference c m (dir i) (qAtom n j * f i)
    rw [map_mul (twist (dir i)), hq, ← mul_sub, mul_left_comm] at h
    exact h

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3.Graded Kernel.Formal Finset
noncomputable section

variable {κ F : Type*} [Fintype κ] [DecidableEq κ] [Field F]

def testB (a : κ × Bool → F) (q t : F) (r : ℕ) (f : κ × Bool → F) : F :=
  ∑ i, (a i ^ r - (q * (a i)⁻¹)^r) * f i * shortWeight a t i

def testC (a : κ × Bool → F) (q t : F) (r : ℕ) (f : κ × Bool → F) : F :=
  ∑ i, (a i - q*t*(a i)⁻¹) *
    (∑ j ∈ range r, a i^j * (q*(a i)⁻¹)^(r-1-j)) * f i * weight univ a t i

theorem testB_vanishes {n m : ℕ} (hm : 0 < m) (r : ℕ) (f : Fin n × Bool → Poly n)
    (hf : ∀ i, twist (dir i) (f i) = f i) :
    Vanishes (embed (base n 1 m) *
      testB (coords n) (Q n) (Q n^m) r (fun i => embed (f i))) := by
  apply vanishes_test 1 m (fun i => letterPoly i ^ r * f i)
  rw [testB,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [modified_B i m hm, map_mul, map_mul, map_mul, hf i, map_pow, map_pow,
    map_pow, embed_letter, twist_letter, ← sub_mul]
  ac_rfl

theorem testC_vanishes {n : ℕ} (m r : ℕ) (f : Fin n × Bool → Poly n)
    (hf : ∀ i, twist (dir i) (f i) = f i) :
    Vanishes (embed (base n 2 m) *
      testC (coords n) (Q n) (Q n^m) r (fun i => embed (f i))) := by
  apply vanishes_test 2 m (fun i => letterPoly i ^ r * f i)
  rw [testC,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_mul, hf i, map_pow, map_pow,
    map_pow, embed_letter, twist_letter, ← sub_mul,
    ← (Commute.all (coords n i) (Q n * (coords n i)⁻¹)).mul_geom_sum₂ r,
    ← mul_assoc, ← mul_assoc, modified_C]
  ac_rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward

open Polynomial Finset

variable {ι F : Type*} [Field F]

private theorem factor_coeff_succ (a : F) (p : F[X]) (k : ℕ) :
    coeff ((1 - C a * X) * p) (k+1) = coeff p (k+1) - a * coeff p k := by
  rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul]

private theorem factor_coeff_zero' (a : F) (p : F[X]) :
    coeff ((1 - C a * X) * p) 0 = coeff p 0 := by
  rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, sub_zero]

theorem low_scale (s : Finset ι) (a : ι → F) (t : F) (k : ℕ) :
    (lowProd s (fun i => t*a i)).coeff k = t^k * (lowProd s a).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
      by_cases hk : k = 0 <;> simp [lowProd, Polynomial.coeff_one, hk]
  | @insert i s hi ih =>
      simp only [lowProd, Finset.prod_insert hi]
      change coeff ((1 - C (t*a i) * X) * lowProd s (fun i => t*a i)) k =
        t^k * coeff ((1 - C (a i) * X) * lowProd s a) k
      by_cases hk : k = 0
      · subst k
        rw [factor_coeff_zero', factor_coeff_zero', ih 0]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [factor_coeff_succ, factor_coeff_succ, ih (k+1), ih k]
        rw [pow_succ]
        ring

theorem low_erase [DecidableEq ι] (s : Finset ι) (a : ι → F) (i : ι)
    (hi : i ∈ s) (k : ℕ) :
    (lowProd (s.erase i) a).coeff (k+1) =
      (lowProd s a).coeff (k+1) + a i * (lowProd (s.erase i) a).coeff k := by
  have hfac : lowProd s a = (1 - C (a i) * X) * lowProd (s.erase i) a := by
    calc
      lowProd s a = lowProd (insert i (s.erase i)) a := by rw [Finset.insert_erase hi]
      _ = (1 - C (a i) * X) * lowProd (s.erase i) a := by
        unfold lowProd
        rw [Finset.prod_insert (by simp)]
  rw [hfac, factor_coeff_succ]
  ring

end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial Finset

variable {ι F : Type*} [DecidableEq ι] [Field F]

theorem low_deriv (s : Finset ι) (a : ι → F) (k : ℕ) :
    ((k+1 : ℕ) : F) * (lowProd s a).coeff (k+1) =
      -(∑ i ∈ s, a i * (lowProd (s.erase i) a).coeff k) := by
  classical
  have hder : derivative (lowProd s a) =
      ∑ i ∈ s, (lowProd (s.erase i) a) * (-C (a i)) := by
    rw [lowProd, derivative_prod_finset]
    apply Finset.sum_congr rfl
    intro i hi
    change (∏ b ∈ s.erase i, (1 - C (a b) * X)) *
      derivative (1 - C (a i) * X) = _
    rw [show derivative (1 - C (a i) * X) = -C (a i) by simp]
    rfl
  calc
    ((k+1 : ℕ) : F) * (lowProd s a).coeff (k+1) =
        coeff (derivative (lowProd s a)) k := by
          rw [coeff_derivative]
          push_cast
          ring
    _ = -(∑ i ∈ s, a i * (lowProd (s.erase i) a).coeff k) := by
      rw [hder, finset_sum_coeff]
      simp only [← C_neg, coeff_mul_C, mul_neg]
      simp [mul_comm]

end BCMacdonald.Ward

/-! All power sums of the interpolation weights. The same convolution
computes both the signed elementary coefficients and the weighted moments. -/
namespace BCMacdonald.Ward
open Polynomial Finset
noncomputable section

variable {ι F : Type*} [DecidableEq ι] [Field F]

theorem low_omitted (s : Finset ι) (a : ι → F) (i : ι) (hi : i ∈ s) (k : ℕ) :
    (lowProd (s.erase i) a).coeff k =
      ∑ j ∈ range (k+1), (lowProd s a).coeff j * (a i)^(k-j) := by
  induction k with
  | zero => simp [low_zero]
  | succ k ih =>
    rw [low_erase s a i hi, ih, sum_range_succ _ (k+1), Nat.sub_self, pow_zero, mul_one,
        add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show k+1-j = k-j+1 by omega, pow_succ]
    ring

theorem low_convolve (s : Finset ι) (a w : ι → F) (k : ℕ) :
    (∑ i ∈ s, w i * a i * (lowProd (s.erase i) a).coeff k) =
      ∑ j ∈ range (k+1), (lowProd s a).coeff j *
        (∑ i ∈ s, a i ^ (k+1-j) * w i) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [low_omitted s a i hi, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [show k+1-j = k-j+1 by omega, pow_succ]
  ring

theorem low_newton (s : Finset ι) (a : ι → F) (k : ℕ) :
    ((k+1 : ℕ) : F) * (lowProd s a).coeff (k+1) =
      -(∑ j ∈ range (k+1), (lowProd s a).coeff j *
        (∑ i ∈ s, a i ^ (k+1-j))) := by
  rw [low_deriv]
  congr 1
  simpa only [one_mul,mul_one] using low_convolve s a (fun _ => 1) k

theorem weight_recurrence [Infinite F] (s : Finset ι) (a : ι → F) (t : F)
    (hinj : Set.InjOn a s) (k : ℕ) :
    (t^(k+1)-1)*(lowProd s a).coeff (k+1) =
      (1-t) * ∑ j ∈ range (k+1), (lowProd s a).coeff j *
        (∑ i ∈ s, a i ^ (k+1-j) * weight s a t i) := by
  have h := congrArg (fun p : F[X] => p.coeff (k+1)) (partial_fraction_low s a t hinj)
  simp only [coeff_sub, coeff_X_mul, finset_sum_coeff, coeff_C_mul, low_scale] at h
  rw [sub_mul, one_mul, h, ← low_convolve, mul_sum]
  exact sum_congr rfl fun i _ => by ring

end
end BCMacdonald.Ward
