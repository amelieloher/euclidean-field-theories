module

public import Phi44Eps.Proofs.S9.Transfer.Symmetry
public import Phi44Eps.Proofs.S9.Transfer.TangentDecay
import Phi44Eps.Proofs.S9.BackwardPath.System
import Phi44Eps.Proofs.S9.LogZ.Jet

/-!
# The drift and the response as terms of the derivative of the drift

The drift is the function `Q ∂^{|I|+1}W̄(h)[v_I]` for `I = ∅`, and the response in the direction `v_j` is the one for `I = {j}` (e.src.B, line 3180; the "first terms" that cancel in the derivation of e.src.transfer).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {X I : Type} [Fintype I] {B : BackwardSystem X} {a b : ℝ} {D : LawData X I}

/-- `log Z` of the `i`-th law at the length `ν_i u`. -/
@[expose] noncomputable def LawData.jet (D : LawData X I) (i : I) (u : ℝ) : SourceJet := logZJet D.ε (D.g i) (D.lam i) (D.ν i * u)

section
variable (H : IsLawSystem B a b D)
include H

theorem IsLawSystem.isSourceJet (i : I) {u : ℝ} (hu : u ∈ Set.Icc a b) : IsSourceJet (D.jet i u) :=
  (logZIsLocalJet D.ε H.eps (D.g i) (D.lam i) _ (H.law i).param (mul_pos (H.factor_pos i) (H.pos hu)) ((H.law i).chi _ (H.mem i hu))).2.1

theorem IsLawSystem.exists_jetBound (i : I) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) : ∃ C, ∀ u ∈ Set.Icc a b, JetBound (D.jet i u) n N 1 C := by
  obtain ⟨C, hC⟩ := (H.law i).jetBound H.eps (Set.Icc_subset_Icc_left (H.one_le i)) hn N
  exact ⟨C, fun u hu => hC _ (H.mem i hu)⟩

/-- **The drift is the term `I = ∅`.** -/
theorem IsLawSystem.drift_push {u : ℝ} (hu : u ∈ Set.Icc a b) {h : X → ℝ} (hh : Grows (posWeight B) h) {l : ℕ} (w : I → Fin l → Field) (x : X) :
    B.drift u h x = ∑ i, ∑' z, D.q u x (i, z) * (D.κ i * jetSeries (D.jet i u) (PathPosed.lawSource D.ρ D.κ i h) (subfamilySnoc (w i) ∅ (Pi.single z 1))) := by
  rw [H.drift, sumDrift]
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun z => ?_
  have hlin := (H.isSourceJet i hu).linear 1 le_rfl _ (H.isSource i hh)
  rw [subfamilySnoc_empty, LawData.mean_eq]
  congr 2
  exact (jetSeries_eq_of_linear hlin fun k => finite_support_single _).2.symm

/-- Summability of the terms of the response for bounded directions. -/
theorem IsLawSystem.summable_response {u : ℝ} (hu : u ∈ Set.Icc a b) {h v : X → ℝ} (hh : Grows (posWeight B) h) (hv : Grows (decayWeight B 0) v) (x : X) (i : I) :
    Summable fun p : Site × Site => D.q u x (i, p.1) * (D.κ i * D.cov i u (PathPosed.lawSource D.ρ D.κ i h) p.1 p.2 * PathPosed.lawSource D.ρ D.κ i v p.2) := by
  obtain ⟨K, t, hK, ht, hk⟩ := H.exists_kernel
  obtain ⟨S, hL⟩ := H.respKernel_isMajorant hK ht 0
  obtain ⟨A, hA⟩ := hv
  have h1 := hL.tsum_le (abs_nonneg A) (e := fun x => ENNReal.ofReal |v x|) (fun x => ENNReal.ofReal_le_ofReal ((hA x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (hL.pos x).le))) x
  rw [ENNReal.tsum_prod', tsum_fintype] at h1
  have h2 := (Finset.single_le_sum (f := fun i => ∑' y, respKernel B D K t x (i, y) * ENNReal.ofReal |v (D.ρ (i, y))|) (fun _ _ => zero_le) (Finset.mem_univ i)).trans h1
  have h3 := BackPath.summable_of_ofReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hk u hu h hh v x i).trans h2))
  refine (h3.mul_left u).congr fun p => ?_
  have := (H.pos hu).ne'
  field_simp

/-- **The response is the term `I = {j}`.** -/
theorem IsLawSystem.response_push {u : ℝ} (hu : u ∈ Set.Icc a b) {h v : X → ℝ} (hh : Grows (posWeight B) h) (hv : Grows (decayWeight B 10) v) {l : ℕ} (w : I → Fin l → Field) (j : Fin l) (hw : ∀ i, w i j = PathPosed.lawSource D.ρ D.κ i v) (x : X) :
    B.response u h v x = ∑ i, ∑' z, D.q u x (i, z) * (D.κ i * jetSeries (D.jet i u) (PathPosed.lawSource D.ρ D.κ i h) (subfamilySnoc (w i) {j} (Pi.single z 1))) := by
  have hv0 : Grows (decayWeight B 0) v := by
    obtain ⟨A, hA⟩ := hv
    refine ⟨|A|, fun x => (hA x).trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (decayWeight_pos B 10 x).le).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg A)))⟩
    have e : decayWeight B 0 x = 1 := by simp [decayWeight]
    rw [e]
    exact decayWeight_le_one B 10 x
  rw [H.response, sumResponse]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(H.summable_response hu hh hv0 x i).tsum_prod]
  refine tsum_congr fun z => ?_
  dsimp only
  rw [tsum_mul_left]
  congr 1
  have hs := H.isSource i hh
  have hJ := H.isSourceJet i hu
  rw [jetSeries_pair (isSymmAt_of_jet hJ one_le_two hs), hw]
  -- the bounds
  obtain ⟨C, hC⟩ := H.exists_jetBound i one_le_two 8
  obtain ⟨A₀, hA₀, hh'⟩ := exists_growsBy hs
  have hdec : ∃ S : ℝ, ∀ y, |PathPosed.lawSource D.ρ D.κ i v y| ≤ S * (siteWeight y ^ 9)⁻¹ := by
    obtain ⟨A, hA⟩ := hv
    have he := H.scale_pos i
    have hm0 : 0 < min 1 (D.e i) := lt_min one_pos he
    refine ⟨|D.κ i| * (|A| * (min 1 (D.e i) ^ 10)⁻¹), fun y => ?_⟩
    have hs' := siteWeight_pos y
    have h1 : decayWeight B 10 (D.ρ (i, y)) ≤ (min 1 (D.e i) ^ 10)⁻¹ * (siteWeight y ^ 9)⁻¹ := by
      rw [decayWeight, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      have h2 : min 1 (D.e i) * siteWeight y ≤ posWeight B (D.ρ (i, y)) := by
        rw [posWeight, H.pos_norm, siteWeight]
        have h1 : 0 ≤ siteNorm y := norm_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right (min_le_right 1 (D.e i)) h1, min_le_left 1 (D.e i)]
      calc _ ≤ min 1 (D.e i) ^ 10 * siteWeight y ^ 10 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_weight y) (by norm_num)) (by positivity)
        _ = (min 1 (D.e i) * siteWeight y) ^ 10 := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 10
    rw [PathPosed.lawSource, abs_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hA _).trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (decayWeight_pos B 10 _).le).trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg A)))) (abs_nonneg _)
  obtain ⟨S, hS⟩ := hdec
  have hsum := summable_jetTerm (hC u hu) (g := 0) (M := 9) ⟨by omega, by omega⟩ hA₀ hh' (slots_snoc (v := fun _ : Fin 1 => PathPosed.lawSource D.ρ D.κ i v) (fun _ => hS) (single_decay z 9))
  have h4 := grad_eq hsum
  rw [grad] at h4
  rw [h4, ← (Equiv.funUnique (Fin 1) Site).symm.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  have h5 : deltas (Fin.snoc (α := fun _ => Site) ((Equiv.funUnique (Fin 1) Site).symm y) z) = deltas (![z, y] ∘ Equiv.swap 0 1) := by
    funext k
    fin_cases k <;> rfl
  have h6 : D.jet i u (1 + 1) (PathPosed.lawSource D.ρ D.κ i h) (deltas (Fin.snoc (α := fun _ => Site) ((Equiv.funUnique (Fin 1) Site).symm y) z)) = D.jet i u 2 (PathPosed.lawSource D.ρ D.κ i h) (deltas ![z, y]) := by
    rw [h5]
    exact isSymmAt_of_jet hJ one_le_two hs _ _
  rw [H.cov_eq i hu hs, h6]
  simp only [Finset.univ_unique, Finset.prod_singleton, Equiv.funUnique_symm_apply, uniqueElim_const]
  rw [LawData.jet]
  ring

end

end Phi44Eps.Proofs.Transfer
