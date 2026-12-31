module

public import SigmaModel.Proofs.Exp.IntegralBase.OuterLocal
public import SigmaModel.Proofs.Obs.Jets.AmbientSmooth

/-! Measurable masked smooth errors in SelectionIntegralBase, L1467–L1468. -/

public section

namespace SigmaModel.IntegralBase

open Filter Set Bg

open Classical in
private noncomputable def sphereConfig {ι : Type} {n : ℕ} (p : Config ι n)
    (v : ι → Amb n) : Config ι n :=
  fun i => if h : v i ∈ Metric.sphere (0 : Amb n) 1 then ⟨v i,h⟩ else p i

private theorem sphereConfig_coe {ι : Type} {n : ℕ} (p q : Config ι n) :
    sphereConfig p (fun i => (q i : Amb n)) = q := by
  classical
  funext i
  simp [sphereConfig]

private theorem config_continuous_real {ι : Type} [Fintype ι] {n : ℕ}
    (p : Config ι n) (f : Config ι n → ℝ)
    (h : ∀ j (A : Fin j → ι → Skew n),
      ContDiffAt ℝ (0 : ℕ) (fun z => f (rotateSpins A z p)) 0) :
    ContinuousAt f p := by
  let F := f ∘ sphereConfig p
  have hf : ContinuousAt (F ∘ moveSpins (fun _ => 1) p) (0 : ι → Amb n) :=
    ((AmbientSmooth.proof 0 (fun _ => 1) p F (fun _ => zero_lt_one)).2 (fun j A => by
      simpa [F,Function.comp_def,sphereConfig_coe] using h j A)).continuousAt
  let T := fun (q : Config ι n) i =>
    (inner ℝ (p i : Amb n) (q i))⁻¹ • (q i : Amb n) - (p i : Amb n)
  have hT0 : T p = 0 := by
    funext i
    simp [T]
  have hT : ContinuousAt T p := by
    apply continuousAt_pi.mpr
    intro i
    have hi : ContinuousAt (fun q : Config ι n => (q i : Amb n)) p :=
      (continuous_subtype_val.comp (continuous_apply i)).continuousAt
    have hinner : ContinuousAt (fun q : Config ι n => inner ℝ (p i : Amb n) (q i)) p :=
      continuousAt_const.inner hi
    exact ((hinner.inv₀ (by simp)).smul hi).sub continuousAt_const
  have hnear : ∀ᶠ q in nhds p, ∀ i, 0 < inner ℝ (p i : Amb n) (q i) := by
    apply eventually_all.mpr
    intro i
    have hi : ContinuousAt (fun q : Config ι n => (q i : Amb n)) p :=
      (continuous_subtype_val.comp (continuous_apply i)).continuousAt
    exact continuousAt_const.eventually_lt (continuousAt_const.inner hi)
      (by simp)
  have he : (F ∘ moveSpins (fun _ => 1) p) ∘ T =ᶠ[nhds p] f := by
    filter_upwards [hnear] with q hq
    have hh : moveSpins (fun _ => 1) p (T q) = fun i => (q i : Amb n) := by
      funext i
      simp only [moveSpins,T,one_smul,add_sub_cancel]
      simp [normalizeVector,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hq i).le),
        smul_smul,(hq i).ne']
    simp [F,Function.comp_def,hh,sphereConfig_coe]
  have hh : ContinuousAt ((F ∘ moveSpins (fun _ => 1) p) ∘ T) p := by
    apply ContinuousAt.comp _ hT
    simpa only [hT0] using hf
  exact hh.congr he

theorem config_continuous {ι 𝕜 : Type} [Fintype ι] [RCLike 𝕜] {n : ℕ}
    (p : Config ι n) (f : Config ι n → 𝕜)
    (h : ∀ j (A : Fin j → ι → Skew n),
      ContDiffAt ℝ (0 : ℕ) (fun z => f (rotateSpins A z p)) 0) :
    ContinuousAt f p := by
  have hr := config_continuous_real p (RCLike.reCLM ∘ f) fun j A =>
    RCLike.reCLM.contDiff.contDiffAt.comp 0 (h j A)
  have hi := config_continuous_real p (RCLike.imCLM ∘ f) fun j A =>
    RCLike.imCLM.contDiff.contDiffAt.comp 0 (h j A)
  have he : f = fun q => (RCLike.reCLM (f q) : 𝕜) +
      (RCLike.imCLM (f q) : 𝕜) * RCLike.I := funext fun q => (RCLike.re_add_im (f q)).symm
  rw [he]
  exact ((RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).continuous.continuousAt.comp hr).add
    (((RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).continuous.continuousAt.comp hi).mul continuousAt_const)

end SigmaModel.IntegralBase


