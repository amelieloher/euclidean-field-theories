module

public import SigmaModel.Statements.Step.Contract
public import SigmaModel.Proofs.Obs.Jets.AmbientSmooth

/-! Local smoothness for MovedIntegrandDomination (L1818–L1823).
The rotation tests give smoothness along any smooth finite collection of spins. -/

public section

namespace SigmaModel.OrbitDomination

open Filter
open scoped Topology

private theorem chart_smooth {I : Type*} [Fintype I] {n r : ℕ}
    {𝕜 : Type*} [RCLike 𝕜] (q : Config I n) (f : (I → Amb n) → 𝕜)
    (hf : ∀ (m : ℕ) (A : Fin m → I → Skew n),
      ContDiffAt ℝ r (fun z => f (fun i => (rotateSpins A z q i : Amb n))) 0) :
    ContDiffAt ℝ r (f ∘ Bg.moveSpins (fun _ => 1) q) 0 := by
  have hre := (AmbientSmooth.proof r (fun _ => 1) q (RCLike.reCLM ∘ f)
    (fun _ => one_pos)).mpr
    (fun m A => RCLike.reCLM.contDiff.contDiffAt.comp 0 (hf m A))
  have him := (AmbientSmooth.proof r (fun _ => 1) q (RCLike.imCLM ∘ f)
    (fun _ => one_pos)).mpr
    (fun m A => RCLike.imCLM.contDiff.contDiffAt.comp 0 (hf m A))
  have h := (RCLike.ofRealCLM.contDiff.contDiffAt.comp 0 hre).add
    ((RCLike.ofRealCLM.contDiff.contDiffAt.comp 0 him).mul contDiffAt_const
      (g := fun _ => (RCLike.I : 𝕜)))
  convert h using 1
  funext x
  exact (RCLike.re_add_im (f (Bg.moveSpins (fun _ => 1) q x))).symm

/-- The finite spin tests imply smoothness on a smooth family of configurations. -/
theorem smooth_local_family {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} {G : Type}
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (I : Finset G) (f : Config G n → 𝕜) (q : D → Config G n) (a : D)
    (hlocal : DependsOn f (I : Set G))
    (hf : ∀ (m : ℕ) (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z (q a))) 0)
    (hq : ∀ x ∈ I, ContDiffAt ℝ r (fun z => (q z x : Amb n)) a) :
    ContDiffAt ℝ r (fun z => f (q z)) a := by
  classical
  let q₀ : Config I n := fun i => q a i
  let extend (p : Config I n) : Config G n := fun x =>
    if h : x ∈ I then p ⟨x, h⟩ else q a x
  let read (p : I → Amb n) : Config I n := fun i =>
    if h : p i ∈ Metric.sphere (0 : Amb n) 1 then ⟨p i, h⟩ else q₀ i
  have hread (p : Config I n) : read (Bg.ambientConfig p) = p := by
    funext i
    simp [read, Bg.ambientConfig]
  let g := f ∘ extend ∘ read
  have hg : ContDiffAt ℝ r (g ∘ Bg.moveSpins (fun _ => 1) q₀) 0 := by
    apply chart_smooth q₀ g
    intro m A
    let A' : Fin m → G → Skew n := fun j x =>
      if h : x ∈ I then A j ⟨x, h⟩ else 0
    have he (z : Fin m → ℝ) : f (extend (rotateSpins A z q₀)) =
        f (rotateSpins A' z (q a)) := by
      apply hlocal
      intro x hx
      change x ∈ I at hx
      simp [extend, rotateSpins, A', q₀, hx]
    change ContDiffAt ℝ r (fun z =>
      f (extend (read (Bg.ambientConfig (rotateSpins A z q₀))))) 0
    simpa only [hread, he] using hf m A'
  let t : D → I → Amb n := fun z i => (q z i : Amb n) - q a i
  have ht : ContDiffAt ℝ r t a := contDiffAt_pi.mpr fun i =>
    (hq i i.property).sub contDiffAt_const
  have hta : t a = 0 := by ext i; exact sub_self _
  have he (z : D) : Bg.moveSpins (fun _ : I => 1) q₀ (t z) =
      Bg.ambientConfig (fun i : I => q z i) := by
    funext i
    simp [Bg.moveSpins, Bg.normalizeVector, t, Bg.ambientConfig, q₀]
  have hcomp : ContDiffAt ℝ r (fun z => (g ∘ Bg.moveSpins (fun _ => 1) q₀) (t z)) a :=
    (hta.symm ▸ hg).comp a ht
  apply hcomp.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  simp only [Function.comp_apply, he, hread, g]
  apply hlocal
  intro x hx
  change x ∈ I at hx
  simp [extend, hx]

end SigmaModel.OrbitDomination
