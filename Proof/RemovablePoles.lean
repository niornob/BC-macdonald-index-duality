import Proof.RankPaths

/-! The vertical shift is fixed and hence vanishes generically. On
the horizontal restriction the shift moves, so use regular descent. -/
namespace BCMacdonald.Ward
open Pole Grid Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {q t T s : K} {b : Fin 4 → K}

namespace LineSystem
variable {h m r l I J : ℕ} {S : Finset (Fin 4)} {u : Fin r → K} {v : Fin l → K}

theorem vertical_field {E : Type*} [Field E] [CharZero E] (φ : K →+* E) (z : E)
    (A : LineSystem q t T b) (hc : ∀ j, lineLetters (φ ∘ b) z j ≠ 0)
    (ho : tupleOmega (φ t) (φ T) (lineLetters (φ ∘ b) z) ∉ φ.fieldRange)
    (H : HasRows (φ q) (φ t) (φ T) (lineLetters (φ ∘ b) z))
    (he : Even S.card) (h3 : 3 ∉ S) (hr : flipRank t T b S = t^h*(q⁻¹)^m)
    (x : ℕ → K) (hx : flipShift t b S + x = mixAlphabet q t u v)
    (i : ColShape) (hout : m+m+l < i.row (h+h+r)) :
    rowsAt H (MvPolynomial.map φ (translateP x (monicP A.independent i))) = 0 := by
  let c := lineLetters (φ ∘ b) z
  have hu : flipRank (φ t) (φ T) c S = (φ t)^h * ((φ q)⁻¹)^m := by
    rw [lineRank_fixed_off _ _ _ _ h3, ← map_flipRank,hr,map_mul,map_pow,map_pow,map_inv₀]
  have hw : flipShift (φ t) c S + (φ ∘ x) =
      mixAlphabet (φ q) (φ t) (φ ∘ u) (φ ∘ v) := by
    rw [lineShift_fixed_off _ _ _ h3,← map_flipShift,← map_mixAlphabet,← hx]
    funext j
    simp only [Function.comp_apply,Pi.add_apply,map_add]
  rw [map_translateP,map_monicP]
  obtain ⟨s,hs⟩ := A.square
  have hs' : (φ s)^2 = φ q := by rw [← map_pow,hs]
  exact mixed_flip_generic_zero hs' (independent_field_map φ A.independent)
    (φ.mem_fieldRange_self q) (φ.mem_fieldRange_self t) ho
    hc he hu H _ hw i hout

set_option maxHeartbeats 850000 in
theorem vertical_zero (A : LineSystem q t T b) (hn : ∀ i, b i ≠ 0)
    (he : Even S.card) (h3 : 3 ∉ S) (hr : flipRank t T b S = t^h*(q⁻¹)^m)
    (x : ℕ → K) (hx : flipShift t b S + x = mixAlphabet q t u v)
    (i : ColShape) (hout : m+m+l < i.row (h+h+r)) :
    A.valV (translateP x (monicP A.independent i)) = 0 := by
  exact vertical_field (E := Frac K) liftK (incl X) A
    (fun j => (lineLetters_regular _ incl_X_regular b j).ne_zero (hn j))
    (pathV_outside A.outside) A.rowsV he h3 hr x hx i hout

set_option maxHeartbeats 950000 in
theorem horizontal_zero (A : LineSystem q t T b) (hn : ∀ i, b i ≠ 0)
    (he : Even S.card) (h3 : 3 ∈ S) (hr : flipRank t T b S = t^h*(q⁻¹)^m)
    (hI : h ≤ I) (hJ : m ≤ J) (hΩ : tupleOmega t T b = (q^J)⁻¹*t^I)
    (x : ℕ → K) (hx : flipShift t b S + x = mixAlphabet q t u v)
    (i : ColShape) (hout : m+m+l < i.row (h+h+r)) :
    Regular (A.valH (translateP x (monicP A.independent i))) 0 := by
  have hz : Regular ((incl (X : K[X]))⁻¹) 1 := by
    simpa only [inv_one] using (incl_X_regular (K := K)).inv one_ne_zero
  have hT : Regular (liftK T * incl X) T := by
    simpa only [mul_one] using (mix_regular_base T).mul incl_X_regular
  have hu : flipRank (liftK t) (liftK T * incl X) (lineLetters (liftK ∘ b) (incl X)⁻¹) S =
      (liftK t)^h * ((liftK q)⁻¹)^m := by
    rw [lineRank_fixed_on _ _ _ _ h3 incl_X_ne, ← map_flipRank,hr,map_mul,map_pow,map_pow,map_inv₀]
  rw [valH,map_translateP,map_monicP]
  refine mixed_flip_zero A.square.choose_spec A.independent hI hJ (lineLetters_regular _ hz b)
    hn hT he hu hΩ ?_ A.rowsH x hx i hout
  intro e
  exact pathH_outside A.outside (e.symm ▸ liftK.mem_fieldRange_self (tupleOmega t T b))

end LineSystem
end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Pole Grid Polynomial
noncomputable section

variable {K : Type*} [Field K]

theorem incl_boxCoeff (q t D : K) (ij : ℕ × ℕ) :
    incl (C (D*q^ij.2*(t⁻¹)^ij.1)) = liftK D * (liftK q)^ij.2 * (liftK t)⁻¹^ij.1 := by
  change liftK (D*q^ij.2*(t⁻¹)^ij.1) = _
  simp only [map_mul,map_pow,map_inv₀]

theorem surface_vertical (q t D : K) (s : Finset (ℕ × ℕ)) :
    incl (vertical (surfaceDen q t D s)) =
      boxDen (liftK q) (liftK t) (liftK D * incl X) s := by
  simp only [surfaceDen, vertical, eval_prod, map_prod, boxDen]
  apply Finset.prod_congr rfl
  intro ij hij
  have hf : (Pole.boxFactor q t D ij).eval 1 =
      1 - C (D*q^ij.2*(t⁻¹)^ij.1) * X := by simp [Pole.boxFactor]
  rw [hf]
  rw [map_sub, map_one, map_mul]
  rw [incl_boxCoeff]
  simp only [boxWeight]
  ring

theorem surface_horizontal (q t D : K) (s : Finset (ℕ × ℕ)) :
    incl (horizontal (surfaceDen q t D s)) =
      boxDen (liftK q) (liftK t) (liftK D * incl X) s := by
  change incl ((surfaceDen q t D s).map (evalRingHom 1)) = _
  simp only [surfaceDen, Polynomial.map_prod, map_prod, boxDen]
  apply Finset.prod_congr rfl
  intro ij hij
  have hf : (Pole.boxFactor q t D ij).map (evalRingHom 1) =
      1 - C (D*q^ij.2*(t⁻¹)^ij.1) * X := by simp [Pole.boxFactor]
  rw [hf]
  rw [map_sub, map_one, map_mul]
  rw [incl_boxCoeff]
  simp only [boxWeight]
  ring

theorem surface_diag (q t D : K) (s : Finset (ℕ × ℕ)) :
    incl (diag (surfaceDen q t D s)) =
      boxDen (liftK q) (liftK t) (liftK D * (incl X)^2) s := by
  simp only [surfaceDen, diag, eval_prod, map_prod, boxDen]
  apply Finset.prod_congr rfl
  intro ij hij
  have hf : (Pole.boxFactor q t D ij).eval X =
      1 - C (D*q^ij.2*(t⁻¹)^ij.1) * X^2 := by simp [Pole.boxFactor, sq, mul_assoc]
  rw [hf]
  rw [map_sub, map_one, map_mul]
  rw [incl_boxCoeff]
  rw [map_pow, boxWeight]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Pole Grid Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {q t T s : K} {b : Fin 4 → K}

namespace LineSystem

def denom (q t T : K) (b : Fin 4 → K) (i : ColShape) :=
  surfaceDen q t (tupleOmega t T b) (diagramCells i.row i.size)

omit [CharZero K] in
theorem denom_vertical (q t T : K) (b : Fin 4 → K) (i : ColShape) :
    pathV T b (paramDen q t i) = incl (vertical (denom q t T b i)) := by
  rw [pathV, paramDen_eval, pathV_omega, denom, surface_vertical]

omit [CharZero K] in
theorem denom_horizontal (q t T : K) (b : Fin 4 → K) (i : ColShape) :
    pathH T b (paramDen q t i) = incl (horizontal (denom q t T b i)) := by
  rw [pathH, paramDen_eval, pathH_omega, denom, surface_horizontal]

omit [CharZero K] in
theorem denom_diag (q t T : K) (b : Fin 4 → K) (i : ColShape) :
    pathD T b (paramDen q t i) = incl (diag (denom q t T b i)) := by
  rw [pathD, paramDen_eval, pathD_omega, denom, surface_diag]

variable (A : LineSystem q t T b)
include A

theorem transfer_zero (i : ColShape) (x : ℕ → K)
    (hv : A.valV (translateP x (monicP A.independent i)) = 0)
    (hh : UnitAt (denom q t T b i) ∨ (Simple (denom q t T b i) ∧
      Regular (A.valH (translateP x (monicP A.independent i))) 0)) :
    Regular (A.valD (translateP x (monicP A.independent i))) 0 := by
  have hp := A.common i x
  dsimp only at hp
  rw [denom_vertical,denom_horizontal,denom_diag,hv] at hp
  rcases hh with hu | ⟨hs,hr⟩
  · exact surface_transfer_unit hu hp regular_zero
  have hn := A.pathD_ne i
  rw [denom_diag] at hn
  simpa only [zero_add,zero_div] using surface_transfer hs hn hp regular_zero hr

end LineSystem
end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {K : Type*} [Field K]

def lineSet (e : ℕ) : Finset (Fin 4) := if e = 0 then ∅ else {0,2}

theorem lineSet_even (e : ℕ) : Even (lineSet e).card := by
  by_cases he : e = 0 <;> simp [lineSet, he]

theorem lineComplement_even (e : ℕ) : Even (lineSet e)ᶜ.card := by
  by_cases he : e = 0 <;> simp [lineSet, he] <;> decide

theorem lineSet_three (e : ℕ) : (3 : Fin 4) ∉ lineSet e := by
  by_cases he : e = 0 <;> simp [lineSet, he]

def LineShifts (q t : K) (b : Fin 4 → K) (x : ℕ → K) (δ e : ℕ) : Prop :=
  (∃ (u : Fin δ → K) (v : Fin e → K),
    flipShift t b (lineSet e) + x = mixAlphabet q t u v) ∧
  (∃ (u : Fin (3*δ) → K) (v : Fin (2-e) → K),
    flipShift t b (lineSet e)ᶜ + x = mixAlphabet q t u v)

theorem lineShifts_B {s q t : K} (hs : s ≠ 0) (hs2 : s^2 = q)
    (ht : t ≠ 0) (hu : Kernel.UnitsAt t) {e : ℕ} (he : e ≤ 1) :
    LineShifts q t ![t,-1,s,-s] 1 1 e := by
  rcases mix_table_B hs hs2 ht hu with ⟨h0,hfull,hpair,hcomp⟩
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · refine ⟨⟨![1], ![], ?_⟩, ⟨![-1,s⁻¹,-s⁻¹], ![s⁻¹,-s⁻¹], ?_⟩⟩
    · simpa [lineSet] using h0
    · simpa [lineSet] using hfull
  · refine ⟨⟨![s⁻¹], ![s⁻¹], ?_⟩, ⟨![1,-1,-s⁻¹], ![-s⁻¹], ?_⟩⟩
    · simpa [lineSet] using hpair
    · simpa [lineSet] using hcomp

theorem lineShifts_C {s q t d : K} (hs : s ≠ 0) (hs2 : s^2 = q)
    (hd : d ≠ 0) (hd2 : d^2 = t) {e : ℕ} (he : e ≤ 1) :
    LineShifts q t ![d,-d,s*d,-(s*d)] 0 0 e := by
  rcases mix_table_C hs hs2 hd hd2 with ⟨h0,hfull,hpair,hcomp⟩
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · refine ⟨⟨![], ![], ?_⟩, ⟨![], ![d/s,-(d/s)], ?_⟩⟩
    · simpa [lineSet] using h0
    · simpa [lineSet] using hfull
  · refine ⟨⟨![], ![d/s], ?_⟩, ⟨![], ![-(d/s)], ?_⟩⟩
    · simpa [lineSet] using hpair
    · simpa [lineSet] using hcomp

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Pole Grid Finset
noncomputable section

variable {K : Type*} [Field K] {q t s : K} {k δ m e : ℕ}

theorem mixedTarget_eq (t s : K) (k m e : ℕ) :
    mixedTarget t s k m e = t^k * (s⁻¹)^(m+m+e) := by
  rw [mixedTarget,pow_add,pow_add,← sq,← pow_mul, mul_comm m 2,
    pow_mul,inv_pow s 2, mul_assoc]

theorem mixedTarget_ne (ht : t ≠ 0) (hs : s ≠ 0) (k m e : ℕ) :
    mixedTarget t s k m e ≠ 0 := by
  rw [mixedTarget_eq]
  exact mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (inv_ne_zero hs))

theorem mixedTarget_sq (t : K) (hsq : s^2 = q) (k m e : ℕ) :
    (mixedTarget t s k m e)^2 = t^(2*k) / q^(m+m+e) := by
  rw [mixedTarget_eq,mul_pow,← pow_mul, mul_comm k 2, ← pow_mul, mul_comm _ 2,
    pow_mul s⁻¹ 2,inv_pow s 2,hsq,inv_pow q,div_eq_mul_inv]

theorem mixedTarget_omega (ht : t ≠ 0) (hsq : s^2 = q)
    (b : Fin 4 → K) (hb : b 0*b 2 = t*s) (hc : b 1*b 3*t^δ = t*s)
    (k m e : ℕ) :
    tupleOmega t (mixedTarget t s k m e) b = poleValue q t k (m+m+e) δ := by
  have hp : (∏ i, b i) = t^2*q/t^δ := by
    rw [eq_div_iff (pow_ne_zero _ ht), Fin.prod_univ_four]
    calc
      _ = (b 0*b 2)*(b 1*b 3*t^δ) := by ring
      _ = _ := by rw [hb,hc,← sq,mul_pow,hsq]
  rw [tupleOmega_prod,hp,mixedTarget_sq t hsq,poleValue]
  field_simp

theorem poleValue_nonzero (p : Parameters q t) (k l δ : ℕ) :
    poleValue q t k l δ ≠ 0 := by
  exact div_ne_zero (mul_ne_zero p.q_ne (pow_ne_zero _ p.t_ne))
    (mul_ne_zero (pow_ne_zero _ p.q_ne) (pow_ne_zero _ p.t_ne))

end
end BCMacdonald.Ward

/-! Section 9. On the first path the shifted moment vanishes identically.
On the second path the resonance is excluded before evaluation of the
moving shift. The simple denominator then transfers the zero. -/
namespace BCMacdonald.Ward
open Pole Grid Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {q t T s : K} {b : Fin 4 → K}

variable {k m e δ : ℕ}

theorem mixed_target_zero (p : Parameters q t) (hs : s ≠ 0) (hsq : s^2 = q)
    (hn : ∀ i, b i ≠ 0) (hb : b 0*b 2 = t*s) (hc : b 1*b 3*t^δ = t*s)
    (hd : δ ≤ 1) (he : e ≤ 1) (x : ℕ → K) (hsh : LineShifts q t b x δ e)
    (A : LineSystem q t (mixedTarget t s k m e) b)
    (i : ColShape) (hout : m+m+e < i.row (k+k+δ)) :
    Regular (A.valD (translateP x (monicP A.independent i))) 0 := by
  obtain ⟨⟨u,v,huv⟩,⟨u',v',huv'⟩⟩ := hsh
  have hr : flipRank t (mixedTarget t s k m e) b (lineSet e) = t^k * (q⁻¹)^m :=
    mix_first_rank p.t_ne hs hsq b hb k m he
  refine A.transfer_zero i x
    (A.vertical_zero hn (lineSet_even e) (lineSet_three e) hr x huv i hout) ?_
  have hΩ := mixedTarget_omega p.t_ne hsq b hb hc k m e
  rw [LineSystem.denom,hΩ]
  by_cases ho : 2*k < δ ∨ m+m+e = 0
  · exact Or.inl (surface_no_pole p ho _)
  have hk : δ ≤ k := by omega
  have hl : 0 < m+m+e := by omega
  have hr' : flipRank t (mixedTarget t s k m e) b (lineSet e)ᶜ =
      t^(k-δ)*(q⁻¹)^(m+e-1) := mix_second_rank p.t_ne hs hsq b hb hc hk he hl
  obtain ⟨_,_,hi,hj,hx,hy⟩ := mix_restriction_indices hk he hl
  refine Or.inr ⟨surface_simple p k (m+m+e) δ _,
    A.horizontal_zero hn (lineComplement_even e) (mem_compl.mpr (lineSet_three e))
      hr' hi hj (mix_target_omega p.t_ne hs hsq b hb hc hk he hl) x huv' i ?_⟩
  rw [hx,hy]
  exact hout

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Pole Grid Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {q t T s : K} {b : Fin 4 → K}

namespace LineSystem
variable {h m I J : ℕ} {S : Finset (Fin 4)}

theorem vertical_regular (A : LineSystem q t T b) (hn : ∀ i, b i ≠ 0)
    (he : Even S.card) (h3 : 3 ∉ S) (hr : flipRank t T b S = t^h*(q⁻¹)^m)
    (hI : h ≤ I) (hJ : m ≤ J) (hΩ : tupleOmega t T b = (q^J)⁻¹*t^I)
    (f : MvPolynomial ℕ K) : ∃ v, Regular (A.valV f) v := by
  have hu : flipRank (liftK t) (liftK T) (lineLetters (liftK ∘ b) (incl X)) S =
      (liftK t)^h * ((liftK q)⁻¹)^m := by
    rw [lineRank_fixed_off _ _ _ _ h3, ← map_flipRank,hr,map_mul,map_pow,map_pow,map_inv₀]
  exact mixed_flip_regular A.square.choose_spec A.independent hI hJ
    (lineLetters_regular _ incl_X_regular b) hn (mix_regular_base _) he hu hΩ
    (pathV_outside A.outside) A.rowsV f

theorem horizontal_regular (A : LineSystem q t T b) (hn : ∀ i, b i ≠ 0)
    (he : Even S.card) (h3 : 3 ∈ S) (hr : flipRank t T b S = t^h*(q⁻¹)^m)
    (hI : h ≤ I) (hJ : m ≤ J) (hΩ : tupleOmega t T b = (q^J)⁻¹*t^I)
    (f : MvPolynomial ℕ K) : ∃ v, Regular (A.valH f) v := by
  have hz : Regular ((incl (X : K[X]))⁻¹) 1 := by
    simpa only [inv_one] using (incl_X_regular (K := K)).inv one_ne_zero
  have hT : Regular (liftK T * incl X) T := by
    simpa only [mul_one] using (mix_regular_base T).mul incl_X_regular
  have hu : flipRank (liftK t) (liftK T * incl X) (lineLetters (liftK ∘ b) (incl X)⁻¹) S =
      (liftK t)^h * ((liftK q)⁻¹)^m := by
    rw [lineRank_fixed_on _ _ _ _ h3 incl_X_ne, ← map_flipRank,hr,map_mul,map_pow,map_pow,map_inv₀]
  exact mixed_flip_regular A.square.choose_spec A.independent hI hJ
    (lineLetters_regular _ hz b) hn hT he hu hΩ (pathH_outside A.outside) A.rowsH f

theorem transfer_regular (A : LineSystem q t T b) (i : ColShape) (x : ℕ → K)
    (hh : UnitAt (denom q t T b i) ∨ (Simple (denom q t T b i) ∧
      (∃ u, Regular (A.valV (translateP x (monicP A.independent i))) u) ∧
      (∃ v, Regular (A.valH (translateP x (monicP A.independent i))) v))) :
    ∃ c, Regular (A.valD (translateP x (monicP A.independent i))) c := by
  have hp := A.common i x
  dsimp only at hp
  rw [denom_vertical,denom_horizontal,denom_diag] at hp
  rcases hh with hu | ⟨hs,⟨u,hv⟩,⟨v,hr⟩⟩
  · obtain ⟨n,p,hx,_,hz⟩ := hp
    have hu' := hu.mul (surface_unit_pow K n)
    have hd : (Pole.diag (denom q t T b i * X^n)).eval 1 ≠ 0 := by
      rw [(at_one _).1]
      exact hu'
    have he := regular_ratio (p := Pole.diag p) hd
    refine ⟨(Pole.diag p).eval 1 / (Pole.diag (denom q t T b i * X^n)).eval 1,?_⟩
    convert he using 1
    rw [eq_div_iff (incl_ne (fun h => hd (by rw [h, eval_zero])))]
    unfold Pole.diag at *
    rw [hz,eval_mul,eval_pow,eval_X,map_mul,map_pow,mul_assoc]
  have hn := A.pathD_ne i
  rw [denom_diag] at hn
  exact ⟨_,surface_transfer hs hn hp hv hr⟩

end LineSystem
end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Pole Grid Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {q t T s : K} {b : Fin 4 → K}

variable {k m e δ : ℕ}

theorem mixed_target_regular (p : Parameters q t) (hs : s ≠ 0) (hsq : s^2 = q)
    (hn : ∀ i, b i ≠ 0) (hb : b 0*b 2 = t*s) (hc : b 1*b 3*t^δ = t*s)
    (hd : δ ≤ 1) (he : e ≤ 1) (x : ℕ → K)
    (A : LineSystem q t (mixedTarget t s k m e) b)
    (i : ColShape) : ∃ v, Regular (A.valD (translateP x (monicP A.independent i))) v := by
  apply A.transfer_regular i x
  rw [LineSystem.denom,mixedTarget_omega p.t_ne hsq b hb hc]
  by_cases ho : 2*k < δ ∨ m+m+e = 0
  · exact Or.inl (surface_no_pole p ho _)
  have hk : δ ≤ k := by omega
  have hl : 0 < m+m+e := by omega
  have hr : flipRank t (mixedTarget t s k m e) b (lineSet e) = t^k * (q⁻¹)^m :=
    mix_first_rank p.t_ne hs hsq b hb k m he
  have hr' : flipRank t (mixedTarget t s k m e) b (lineSet e)ᶜ =
      t^(k-δ)*(q⁻¹)^(m+e-1) := mix_second_rank p.t_ne hs hsq b hb hc hk he hl
  obtain ⟨hi,hj,hi',hj',_,_⟩ := mix_restriction_indices hk he hl
  have hΩ := mix_target_omega p.t_ne hs hsq b hb hc hk he hl
  exact Or.inr ⟨surface_simple p k (m+m+e) δ _,
    A.vertical_regular hn (lineSet_even e) (lineSet_three e) hr hi hj hΩ _,
    A.horizontal_regular hn (lineComplement_even e) (mem_compl.mpr (lineSet_three e))
      hr' hi' hj' hΩ _⟩

end
end BCMacdonald.Ward
