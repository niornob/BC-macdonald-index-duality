import Proof.Transport

namespace BCMacdonald.Ward
open MvPolynomial Symmetric
noncomputable section

variable {F E : Type*} [Field F] [Field E]

def squareSub (δ : F) (i : ℕ) : MvPolynomial ℕ F :=
  C (2:F)⁻¹ * ((X i + C (1-δ))^2 + C (2*δ-1) * (X (2*i+1) + C (1-δ)))

def squareInput (q t δ : F) (b : ℕ) : MvPolynomial ℕ F :=
  aeval (squareSub δ) (kernelBase q t b)

private theorem eval_substitution (x : ℕ → F) (g : ℕ → MvPolynomial ℕ F)
    (p : MvPolynomial ℕ F) :
    eval x (aeval g p) = eval (fun i => eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]

theorem eval_squareInput [CharZero F] (q t δ : F) (b : ℕ) (x : ℕ → F) :
    eval x (squareInput q t δ b) =
      dualRow q t (squareAlphabet δ (x + fun _ => 1-δ)) b := by
  rw [squareInput, eval_substitution]
  have he : (fun i => eval x (squareSub δ i)) = squareAlphabet δ (x + fun _ => 1-δ) := by
    funext i
    simp [squareSub, squareAlphabet, Pi.add_apply]
    ring
  rw [he, eval_kernelBase]

private theorem map_substitution (φ : F →+* E) (g : ℕ → MvPolynomial ℕ F)
    (p : MvPolynomial ℕ F) :
    MvPolynomial.map φ (aeval g p) =
      aeval (fun i => MvPolynomial.map φ (g i)) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp]

theorem map_squareInput [CharZero F] [CharZero E]
    (φ : F →+* E) (q t δ : F) (b : ℕ) :
    MvPolynomial.map φ (squareInput q t δ b) =
      squareInput (φ q) (φ t) (φ δ) b := by
  rw [squareInput, map_substitution, map_kernelBase]
  have he : (fun i => MvPolynomial.map φ (squareSub δ i)) = squareSub (φ δ) := by
    funext i
    simp only [squareSub, map_mul, map_pow, map_add, map_sub, map_C,
      map_inv₀, map_ofNat, map_one, map_X]
  rw [he]
  rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {φ : R →+* F}

attribute [local instance] half_charZero

theorem value_squareInput {m b : ℕ} {a : K} {d : Half} (ha : ValueAt (atLevel m) a d)
    {x : ℕ → K} {y : ℕ → Half} (hx : ∀ i, ValueAt (atLevel m) (x i) (y i)) :
    ValueAt (atLevel m) (eval x (squareInput q t a b))
      (eval y (squareInput qSeries (qSeries^m) d b)) := by
  rw [eval_squareInput,eval_squareInput]
  apply value_dualRow (value_q m) (value_t m) Quadratic.qSeries_units
  intro i
  have h := (value_one (atLevel m)).sub ha
  have h2 : ValueAt (atLevel m) 2 2 := by simpa using value_natCast (atLevel m) 2
  simp only [squareAlphabet,Pi.add_apply]
  exact ((((hx i).add h).pow 2).add (((h2.mul ha).sub (value_one _)).mul
    ((hx (2*i+1)).add h))).div h2 (by norm_num)

theorem levels_certificate {n e b : ℕ} {c δ : K} {d : Half}
    (hd : ∀ m, ValueAt (atLevel m) δ d)
    (H : RowCertificate q t n e (squareInput q t δ b) c) :
    OnLevels (fun m => ∀ z, ValueAt (atLevel m) c z →
      RowCertificate qSeries (qSeries^m) n e (squareInput qSeries (qSeries^m) d b) z) := by
  obtain ⟨l,hl⟩ := H
  obtain ⟨s,hs,hh⟩ := levels_rows n e l
  refine ⟨s,hs,fun m hm ok z hz => ?_⟩
  obtain ⟨k,hk⟩ := hh m hm ok
  refine ⟨k,?_⟩
  apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → Half))
    (fun _ => Set.infinite_range_of_injective (Nat.cast_injective (R := Half)))
  intro y hy
  have h (i : ℕ) : ∃ j : ℕ, (j:Half) = y i := hy i (Set.mem_univ _)
  choose x he using h
  have hx (i : ℕ) : ValueAt (atLevel m) (x i:K) (y i) := by
    rw [← he i]
    exact value_natCast _ _
  have hx' : ValueAt (atLevel m)
      (eval (fun i => (x i:K)) (squareInput q t δ b))
      (eval y (squareInput qSeries (qSeries^m) d b)) :=
    value_squareInput (hd m) hx
  rw [hl,map_add,eval_C] at hx'
  rw [map_add,eval_C]
  exact hx'.unique (hz.add (hk _ _ hx))

theorem levels_common (n b : ℕ) (hn : 0 < n) :
    OnLevels (fun m => ∃ c,
      RowCertificate qSeries (qSeries^m) n 0 (squareInput qSeries (qSeries^m) 0 b) c ∧
      RowCertificate qSeries (qSeries^m) n 1 (squareInput qSeries (qSeries^m) 1 b) c) := by
  obtain ⟨c,hB,hC⟩ := common_row_certificate n b hn
  have he : strictPoly b = squareInput q t 0 b := by
    apply MvPolynomial.funext
    intro x
    rw [eval_strictPoly,eval_squareInput,sub_zero]
    rfl
  have hf : weakPoly b = squareInput q t 1 b := by
    apply MvPolynomial.funext
    intro x
    rw [eval_weakPoly,eval_squareInput,sub_self,show (fun _ : ℕ => (0:K)) = 0 from rfl,add_zero]
  rw [he] at hB
  rw [hf] at hC
  have H := levels_certificate (fun m => value_zero (atLevel m)) hB
  have G := levels_certificate (fun m => value_one (atLevel m)) hC
  have H' := H.combine G (W := fun m => ∀ z, ValueAt (atLevel m) c z →
      RowCertificate qSeries (qSeries^m) n 0 (squareInput qSeries (qSeries^m) 0 b) z ∧
      RowCertificate qSeries (qSeries^m) n 1 (squareInput qSeries (qSeries^m) 1 b) z)
      (fun _ _ h g z hz => ⟨h z hz,g z hz⟩)
  apply (levels_scalar c).combine H'
  rintro m _ ⟨z,hz⟩ h
  exact ⟨z,h z hz⟩

end
end BCMacdonald.Generic

namespace BCMacdonald.Ward
open Finset PowerSeries SD3.Graded Kernel.Formal
noncomputable section

theorem qScalar_project_shift {n : ℕ} {f : Poly n} (hf : QScalar f) (j : ℕ) :
    project (qAtom n j * f) = X^j * project f := by
  induction hf with
  | zero => simp [qAtom]
  | @mono r a =>
      rw [qAtom, project_atom_mul, project_atom]
      simp
  | @add f g hf hg ihf ihg =>
      rw [mul_add, map_add, ihf, ihg, map_add, mul_add]

theorem qScalar_slice_project_shift {n : ℕ} {f : Poly n} (hf : QScalar f)
    (c : ℤ) (m b j : ℕ) :
    project (qAtom n j * (f * slice n c m b)) =
      X^j * project (f * slice n c m b) := by
  calc
    project (qAtom n j * (f * slice n c m b)) =
        project ((qAtom n j * f) * slice n c m b) := by rw [← mul_assoc]
    _ = project (qAtom n j * f) * project (slice n c m b) :=
        project_scalar_slice (qScalar_mul (QScalar.mono j 1) hf) c m b
    _ = (X^j * project f) * project (slice n c m b) := by rw [qScalar_project_shift hf]
    _ = X^j * project (f * slice n c m b) := by
        rw [project_scalar_slice hf]
        ring

theorem tracks_letterLift (n : ℕ) (c : ℤ) (m b : ℕ) :
    Tracks (embed (PowerSeries.coeff b (letterLift n c m)))
      (PowerSeries.coeff b (ct (letterLift n c m))) := by
  classical
  let P : Poly n := PowerSeries.coeff b (letterLift n c m)
  refine ⟨P, rfl, ?_⟩
  intro j
  have hcoeff : P = ∑ p ∈ antidiagonal b,
      PowerSeries.coeff p.1 (commonLift n m) * slice n c m p.2 := by
    dsimp [P, letterLift]
    rw [coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [rootLift, coeff_mk]
  calc
    project (qAtom n j * P) =
        ∑ p ∈ antidiagonal b,
          project (qAtom n j *
            (PowerSeries.coeff p.1 (commonLift n m) * slice n c m p.2)) := by
      rw [hcoeff, Finset.mul_sum, map_sum]
    _ = ∑ p ∈ antidiagonal b,
        X^j * project (PowerSeries.coeff p.1 (commonLift n m) * slice n c m p.2) := by
          apply sum_congr rfl
          intro p hp
          exact qScalar_slice_project_shift (scalar_commonLift n m p.1) c m p.2 j
    _ = X^j * ∑ p ∈ antidiagonal b,
        project (PowerSeries.coeff p.1 (commonLift n m) * slice n c m p.2) := by
          rw [← Finset.mul_sum]
    _ = X^j * PowerSeries.coeff b (ct (letterLift n c m)) := by
          rw [coeff_ct, ← map_sum, ← hcoeff]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Kernel Kernel.Formal Alphabet PowerSeries
noncomputable section

variable {n m : ℕ} {F : Type*} [Field F] [CharZero F] (A : LevelScalars n F)

theorem LevelScalars.eval_square (m b : ℕ) (δ : F) :
    A.evalPowers (squareInput A.q (A.q^m) δ b) =
      Symmetric.dualRow (Q n) (Q n^m) (squareAlphabet (A.torusMap δ)
        (sums (torus n).torus + fun _ => 1-A.torusMap δ)) b := by
  letI : CharZero (K n) := char_zero n
  have he : (fun j => ps (coords n) (j+1)) = sums (torus n).torus :=
    funext fun j => (torus_ps n j).symm
  rw [LevelScalars.evalPowers,map_squareInput,map_pow,A.q_eq,he,eval_squareInput]

theorem LevelScalars.strict_lift (hm : 0 < m) (b : ℕ) :
    embed (coeff b (letterLift n 1 m)) =
      embed (base n 1 m) * A.evalPowers (squareInput A.q (A.q^m) 0 b) := by
  letI : CharZero (K n) := char_zero n
  have h : (fun _ : ℕ => (1:K n)) = letter (1:K n) := by
    funext j
    simp [letter]
  rw [← coeff_map, (map_letterLift n m hm).1, weightedB, coeff_C_mul,embed_baseWeight,
    A.eval_square, map_zero, sub_zero,h,← sums_cons,square_strict,strict,
    ← series_list (q_units n) ((q_units n).power hm),series,coeff_mk]

theorem LevelScalars.weak_lift (hm : 0 < m) (b : ℕ) :
    embed (coeff b (letterLift n 2 m)) =
      embed (base n 2 m) * A.evalPowers (squareInput A.q (A.q^m) 1 b) := by
  letI : CharZero (K n) := char_zero n
  rw [← coeff_map, (map_letterLift n m hm).2, weightedC, coeff_C_mul,embed_baseWeight,
    A.eval_square, map_one, sub_self,show (fun _ : ℕ => (0:K n)) = 0 from rfl,add_zero,
    square_weak, weak, ← series_list (q_units n) ((q_units n).power hm),series,coeff_mk]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Kernel.Formal Quadratic Generic PowerSeries
noncomputable section

theorem average_degree_lift (A : QV) (hA : constantCoeff (mass A) ≠ 0) (b : ℕ) :
    liftQ (constantCoeff A) * Generic.evenSeries (coeff b (average A)) = liftQ (coeff b A) := by
  have he := congrArg (coeff b) (clear_average hA)
  rw [coeff_C_mul, rationalQV, coeff_map] at he
  exact (map_mul Generic.evenSeries _ _).symm.trans (congrArg Generic.evenSeries he)

/-- Clear only scalar denominators, with integer Laurent representatives
given by the original two letter integrands. -/
theorem letter_average_equal {n m b : ℕ} (hm : 0 < m) {z : Half}
    (hB : ClearedCT (embed (coeff b (letterLift n 1 m))) (levelMass n m 0 * z))
    (hC : ClearedCT (embed (coeff b (letterLift n 2 m))) (levelMass n m 1 * z)) :
    coeff b (avgB n m) = coeff b (avgC n m) := by
  have HB := (average_degree_lift _ (mass_ne_zero n 1 m (.inl rfl) hm) b).trans
    (hB.project (tracks_letterLift n 1 m b))
  have HC := (average_degree_lift _ (mass_ne_zero n 2 m (.inr rfl) hm) b).trans
    (hC.project (tracks_letterLift n 2 m b))
  rw [ct_mass] at HB HC
  have hb : Generic.evenSeries (coeff b (avgB n m)) = z :=
    mul_left_cancel₀ (levelMass_ne n hm (Or.inl (rfl : (0:ℕ) = 0))) HB
  have hc : Generic.evenSeries (coeff b (avgC n m)) = z :=
    mul_left_cancel₀ (levelMass_ne n hm (Or.inr (rfl : (1:ℕ) = 1))) HC
  exact evenSeries_injective (hb.trans hc.symm)

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward Kernel.Formal
noncomputable section

attribute [local instance] half_charZero LevelScalars.levelField_charZero

theorem levelQ_nonzero : levelQ ≠ 0 := by
  intro he
  have H := seriesScalar_q
  rw [he,map_zero] at H
  exact even_X_ne H.symm

theorem average_on_levels (n b : ℕ) (hn : 0 < n) :
    OnLevels (fun m => PowerSeries.coeff b (avgB n m) = PowerSeries.coeff b (avgC n m)) := by
  obtain ⟨s,hs,h⟩ := levels_common n b hn
  refine ⟨s,hs,fun m hm ok => ?_⟩
  obtain ⟨c,hB,hC⟩ := h m hm ok
  let A := levelScalars n
  let f := squareInput levelQ (levelQ^m) 0 b
  let g := squareInput levelQ (levelQ^m) 1 b
  have H : RowCertificate (seriesScalar A.q) (seriesScalar (A.q^m)) n 0
      (MvPolynomial.map seriesScalar f) c := by
    change RowCertificate (seriesScalar levelQ) (seriesScalar (levelQ^m)) _ _ _ _
    unfold f
    rw [map_squareInput,map_zero,map_pow,seriesScalar_q]
    exact hB
  have G : RowCertificate (seriesScalar A.q) (seriesScalar (A.q^m)) n 1
      (MvPolynomial.map seriesScalar g) c := by
    change RowCertificate (seriesScalar levelQ) (seriesScalar (levelQ^m)) _ _ _ _
    unfold g
    rw [map_squareInput,map_one,map_pow,seriesScalar_q]
    exact hC
  obtain ⟨z,hz,hz'⟩ := A.certificate_pair_CT seriesScalar hn hm levelQ_nonzero H G
  apply letter_average_equal hm (z := z)
  · rw [A.strict_lift hm b]
    exact hz
  · rw [A.weak_lift hm b]
    exact hz'

end
end BCMacdonald.Generic

namespace BCMacdonald

/-- Equality of every signed sum at independent q, t and v degrees. -/
theorem all_coefficients : AllRanks := by
  intro n hn
  exact Generic.duality_of_good_levels n (fun b => Generic.average_on_levels n b hn)

/-- Equality of the raw integer constant-term coefficients, with no
normalizing factor and no relation imposed on the three indices. -/
theorem raw_coeff_eq (n : ℕ) (hn : 1 ≤ n) (k a b : ℕ) :
    SD3.coeff n 1 k a b = SD3.coeff n 2 k a b :=
  all_coefficients n hn k a b

end BCMacdonald
