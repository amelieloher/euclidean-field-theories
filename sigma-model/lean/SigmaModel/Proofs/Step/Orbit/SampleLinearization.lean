module

public import SigmaModel.Proofs.Step.Orbit.GraphLinearization
public import SigmaModel.Proofs.Exp.TransferBound.Chart
public import SigmaModel.Proofs.Exp.TransferSmooth.Graph

/-! Linearization of a small noisy sample, prior to subtraction of the sampled anchor
(L1831–L1835). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter
open scoped Topology

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem tang_jet {r n : ℕ} {e v : D → Amb n} {x : D} {A B : ℝ}
    (he : LiftFlatScore.JetAt r e x B) (hv : LiftFlatScore.JetAt r v x A) :
    LiftFlatScore.JetAt r (fun z => tang (e z) (v z)) x (A + 2 ^ r * (2 ^ r * B * A) * B) :=
  hv.sub ((he.inner hv).smul_fun he)

private theorem pole_projection_difference {r n : ℕ} (e : D → Sph n) (e₀ : Sph n)
    (z : Amb n) (x : D) (A : ℝ) (hA : A ≤ 1)
    (he : LiftFlatScore.JetAt r (fun t => (e t : Amb n) - e₀) x A) (hz : ‖z‖ ≤ A) :
    LiftFlatScore.JetAt r (fun t => tang (e t : Amb n) z - tang (e₀ : Amb n) z) x
      (3 * (2 : ℝ) ^ (2 * r) * A ^ 2) := by
  have hA0 := he.nonneg
  let d := fun t => (e t : Amb n) - e₀
  have he' : LiftFlatScore.JetAt r (fun t => (e t : Amb n)) x 2 := by
    have h := he.add (LiftFlatScore.JetAt.const r (e₀ : Amb n) x)
    have hfun : (fun t => d t + (e₀ : Amb n)) = fun t => (e t : Amb n) := by
      funext t
      simp [d]
    rw [show (fun t => ((e t : Amb n) - e₀) + e₀) = fun t => (e t : Amb n) from hfun] at h
    exact h.mono (by simp; linarith)
  have hZ := LiftFlatScore.JetAt.const r z x
  have h₁ := (he'.inner hZ).smul_fun he
  have h₂ := (he.inner hZ).smul_fun (LiftFlatScore.JetAt.const r (e₀ : Amb n) x)
  have hfun : (fun t => tang (e t : Amb n) z - tang (e₀ : Amb n) z) =
      fun t => -(inner ℝ (e t : Amb n) z • d t +
        inner ℝ (d t) z • (e₀ : Amb n)) := by
    funext t
    simp only [tang, d, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hfun]
  have h := (h₁.add h₂).smul (-1)
  refine (h.congr (Filter.Eventually.of_forall fun _ => neg_one_smul ℝ _ |>.symm)).mono ?_
  simp only [Real.norm_eq_abs, abs_neg, abs_one, one_mul]
  rw [show ‖(e₀ : Amb n)‖ = 1 by simp, Nat.mul_comm 2 r, pow_mul]
  calc
    _ ≤ 2 ^ r * (2 ^ r * 2 * A) * A + 2 ^ r * (2 ^ r * A * A) * 1 := by
      gcongr
    _ = _ := by ring

/-- The sampled graph spin equals the predicted spin plus the fixed-pole projected
noise, up to a second-order jet. All radii are measured in the ambient norm. -/
theorem sample_linearization (r : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {n : ℕ} (e p : D → Sph n) (e₀ : Sph n) (z : Amb n) (x : D) (A : ℝ), A ≤ δ →
      LiftFlatScore.JetAt r (fun t => (e t : Amb n) - e₀) x A →
      LiftFlatScore.JetAt r (fun t => (p t : Amb n) - e₀) x A → ‖z‖ ≤ A →
      LiftFlatScore.JetAt r (fun t => (chartSpin (e t) (tang (e t : Amb n) ((p t : Amb n) + z)) :
        Amb n) - p t - tang (e₀ : Amb n) z) x (C * A ^ 2) := by
  obtain ⟨J, hJ, hj⟩ := graph_linearization r
  let K : ℝ := 3 + (2 : ℝ) ^ r * ((2 : ℝ) ^ r * 2 * 3) * 2
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [show 0 ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ r * 2 * 3) * 2 by positivity]
  refine ⟨(4 * K)⁻¹, 4 * J * K ^ 2 + 3 * (2 : ℝ) ^ (2 * r), by positivity,
    by positivity, ?_⟩
  intro D _ _ n e p e₀ z x A hA he hp hz
  have hA0 := he.nonneg
  have hA1 : A ≤ 1 / 4 :=
    hA.trans ((inv_anti₀ (by norm_num : (0 : ℝ) < 4) (by linarith : 4 ≤ 4 * K)).trans_eq
      (by norm_num))
  have hA2 : K * A ≤ 1 / 2 := by
    have ha' : A ≤ 1 / (4 * K) := by simpa only [one_div] using hA
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * K)).mp ha'
    nlinarith
  have he' : LiftFlatScore.JetAt r (fun t => (e t : Amb n)) x 2 := by
    have heq : (fun t => (e t : Amb n)) = fun t => ((e t : Amb n) - e₀) + e₀ := by
      funext t
      abel
    rw [heq]
    exact (he.add (LiftFlatScore.JetAt.const r (e₀ : Amb n) x)).mono (by simp; linarith)
  let d := fun t => (p t : Amb n) - e t
  let v := fun t => tang (e t : Amb n) ((p t : Amb n) + z)
  let w := fun t => tang (e t : Amb n) (p t : Amb n)
  have hd : LiftFlatScore.JetAt r d x (2 * A) := by
    have heq : d = fun t => ((p t : Amb n) - e₀) - ((e t : Amb n) - e₀) := by
      funext t
      simp only [d]
      abel
    rw [heq]
    exact (hp.sub he).mono (by ring_nf; exact le_rfl)
  have hv' := tang_jet he' ((hd.add (LiftFlatScore.JetAt.const r z x)).mono
    (show 2 * A + ‖z‖ ≤ 3 * A by linarith))
  have hw' := tang_jet he' (hd.mono (show 2 * A ≤ 3 * A by linarith))
  have hv : LiftFlatScore.JetAt r v x (K * A) := by
    have heq : v = fun t => tang (e t : Amb n) (d t + z) := by
      funext t
      let L := tangL (e t : Amb n)
      change L ((p t : Amb n) + z) = L ((p t : Amb n) - e t + z)
      have hzero : L (e t : Amb n) = 0 := by
        change tang (e t : Amb n) (e t) = 0
        simp [tang]
      rw [map_add, map_add, map_sub, hzero, sub_zero]
    rw [heq]
    convert hv' using 1
    dsimp [K]
    ring
  have hw : LiftFlatScore.JetAt r w x (K * A) := by
    have heq : w = fun t => tang (e t : Amb n) (d t) := by
      funext t
      simp [w, d, tang, inner_sub_right, sub_smul]
    rw [heq]
    convert hw' using 1
    dsimp [K]
    ring
  have htan (t : D) (a : Amb n) : inner ℝ (e t : Amb n) (tang (e t : Amb n) a) = 0 := by
    simp [tang, inner_sub_right, real_inner_smul_right]
  have hq := hj e v x (K * A) 2 hA2 he' hv (fun t => htan t _)
  have hpred := hj e w x (K * A) 2 hA2 he' hw (fun t => htan t _)
  have hproj := pole_projection_difference e e₀ z x A (by linarith) he hz
  have hclose : ‖(p x : Amb n) - e x‖ ≤ 2 * A := by
    simpa [d, norm_iteratedFDeriv_zero] using hd.norm_le 0 (Nat.zero_le r)
  have hdot : 0 < inner ℝ (e x : Amb n) (p x : Amb n) := by
    have hh := norm_sub_sq_real (p x : Amb n) (e x : Amb n)
    simp only [show ‖(p x : Amb n)‖ = 1 by simp, show ‖(e x : Amb n)‖ = 1 by simp,
      ] at hh
    rw [real_inner_comm (e x : Amb n) (p x : Amb n)] at hh
    nlinarith [norm_nonneg ((p x : Amb n) - e x)]
  have hpc : ContinuousAt (fun t => (p t : Amb n)) x := by
    have hh := hp.smooth.continuousAt.add
      (show ContinuousAt (fun _ : D => (e₀ : Amb n)) x from continuousAt_const)
    have heq : ((fun t => (p t : Amb n) - e₀) + fun _ => (e₀ : Amb n)) =
        fun t => (p t : Amb n) := by funext t; simp
    rwa [heq] at hh
  have hpredEq : (fun t => (chartSpin (e t) (w t) : Amb n)) =ᶠ[𝓝 x]
      fun t => (p t : Amb n) := by
    filter_upwards [continuousAt_const.eventually_lt (he'.smooth.continuousAt.inner hpc) hdot]
      with t ht
    have htw : tang (e t : Amb n) (w t) = w t := by
      unfold tang
      rw [show inner ℝ (e t : Amb n) (w t) = 0 from htan t (p t : Amb n),
        zero_smul, sub_zero]
    have hh : chartSpin (e t) (w t) = chartSpin (e t) (p t : Amb n) :=
      TransferSmooth.chartSpin_congr_tang _ htw
    exact congrArg Subtype.val (hh.trans (DensityTransferBound.chartSpin_tang
      (e t) (p t) ht.le))
  have hpred' : LiftFlatScore.JetAt r (fun t => (p t : Amb n) - e t - w t) x
      (J * 2 * (K * A) ^ 2) := hpred.congr (by
    filter_upwards [hpredEq] with t ht
    rw [ht])
  have hfull := (hq.sub hpred').add hproj
  refine (hfull.congr (Filter.Eventually.of_forall fun t => ?_)).mono ?_
  · dsimp [v, w]
    have ht : tang (e t : Amb n) ((p t : Amb n) + z) =
        tang (e t : Amb n) (p t) + tang (e t : Amb n) z := by
      exact map_add (tangL (e t : Amb n)) _ _
    rw [ht]
    abel
  · ring_nf
    exact le_rfl

end SigmaModel.Orbit



