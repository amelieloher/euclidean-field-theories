module

public import SigmaModel.Proofs.Obs.Jets.AmbientSmooth
public import SigmaModel.Proofs.Obs.Jets.SpinJetOfRotationDeriv
public import SigmaModel.Proofs.Bg.Sphere.Calculus.SpinExtension

/-!
# Local ambient extensions for SpinActionSmoothing

Use the rotation jets through order six in L3267–L3269 on the finite patch.
The rescaling follows this repository's Loc/Near/SmoothTerms.lean.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.SpinSmoothing

open Bg

open Classical in
private noncomputable def sphereRead {ι : Type*} {n : ℕ} (q : Config ι n)
    (p : ι → Amb n) : Config ι n := fun x =>
  if h : p x ∈ Metric.sphere (0 : Amb n) 1 then ⟨p x, h⟩ else q x

private theorem sphereRead_ambient {ι : Type*} {n : ℕ} (q p : Config ι n) :
    sphereRead q (ambientConfig p) = p := by
  funext x
  unfold sphereRead
  rw [dite_eq_left (show ambientConfig p x ∈ Metric.sphere 0 1 from (p x).property)]
  rfl

/-- Turn the scaled mixed rotation derivatives on the patch into a local ambient jet. -/
theorem scaled_patch_jet (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] {n : ℕ} (u N : ℝ) (q : Config ι n) (F : Config ι n → ℝ),
        0 < u → u ≤ 1 →
        (∀ (m : ℕ) (A : Fin m → ι → Skew n),
          ContDiffAt ℝ r (fun z => F (rotateSpins A z q)) 0) →
        (∀ m ≤ r, ∀ A : Fin m → ι → Skew n,
          (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
          |iteratedFDeriv ℝ m (fun z => F (rotateSpins A z q)) 0 (fun j => Pi.single j 1)| ≤ N) →
        ∃ f : (ι → Amb n) → ℝ, (∀ p, f (ambientConfig p) = F p) ∧
          ContDiffAt ℝ r f (ambientConfig q) ∧
          ∀ j ≤ r, ‖iteratedFDeriv ℝ j f (ambientConfig q)‖ ≤ C * N * u⁻¹ ^ j := by
  obtain ⟨C, hC, hspin⟩ := SpinJetOfRotationDeriv.proof r
  refine ⟨(r.factorial : ℝ) * C, by positivity, ?_⟩
  intro ι _ n u N q F hu hu₁ hs hj
  let H := F ∘ sphereRead q
  let g := H ∘ moveSpins (fun _ : ι => u) q
  have hE (m : ℕ) (A : Fin m → ι → Skew n) (z : Fin m → ℝ) :
      H (fun x => (rotateSpins A z q x : Amb n)) = F (rotateSpins A z q) :=
    congrArg F (sphereRead_ambient q (rotateSpins A z q))
  have hg : ContDiffAt ℝ r g 0 := (AmbientSmooth.proof r (fun _ : ι => u) q H
    (fun _ => hu)).2 (fun m A => by simpa only [hE] using hs m A)
  have hJ := hspin (fun _ : ι => u) 1 N q H le_rfl (fun _ => ⟨hu, hu₁⟩) hg
    (fun m hm A hA => by simpa only [hE] using hj m hm A hA)
  rw [one_pow, mul_one] at hJ
  let L : (ι → Amb n) →L[ℝ] (ι → Amb n) := u⁻¹ • ContinuousLinearMap.id ℝ _
  let f := fun p => g (L (p - ambientConfig q))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p
    have he : moveSpins (fun _ : ι => u) q (L (ambientConfig p - ambientConfig q)) =
        ambientConfig p := by
      funext x
      simp [L, moveSpins, ambientConfig, smul_smul, hu.ne', normalizeVector]
    simp only [f, g, Function.comp_apply, he, H, sphereRead_ambient]
  · let a := fun p => L (p - ambientConfig q)
    have ha : ContDiff ℝ r a := L.contDiff.comp (contDiff_id.sub contDiff_const)
    have h0 : ContDiffAt ℝ r g (a (ambientConfig q)) := by simpa [a] using hg
    exact h0.comp _ ha.contDiffAt
  · intro j hjr
    have hjg : ‖iteratedFDeriv ℝ j g 0‖ ≤ r.factorial * (C * N) := by
      have hh := Finset.single_le_sum
        (f := fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k g 0‖)
        (s := Finset.range (r + 1)) (fun k _ => by positivity)
        (Finset.mem_range.mpr (by omega : j < r + 1))
      have hx := (inv_mul_le_iff₀ (show (0 : ℝ) < j.factorial by positivity)).mp (hh.trans hJ)
      have hCN : 0 ≤ C * N := nonneg_of_mul_nonneg_right
        ((norm_nonneg _).trans hx) (by positivity)
      have hjf : (j.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hjr
      exact hx.trans (mul_le_mul_of_nonneg_right hjf hCN)
    change ‖iteratedFDeriv ℝ j (fun p => (g ∘ L) (p + -ambientConfig q))
      (ambientConfig q)‖ ≤ _
    rw [iteratedFDeriv_comp_add_right, add_neg_cancel]
    obtain ⟨s, hsn, hgs⟩ := hg.contDiffOn le_rfl (by simp)
    obtain ⟨v, hvs, hv, h0⟩ := mem_nhds_iff.mp hsn
    have hpre : IsOpen (L ⁻¹' v) := hv.preimage L.continuous
    have h0L : (0 : ι → Amb n) ∈ L ⁻¹' v := by simpa using h0
    have he := L.iteratedFDerivWithin_comp_right (hgs.mono hvs) hv.uniqueDiffOn
      hpre.uniqueDiffOn h0L (i := j) (by exact_mod_cast hjr)
    rw [iteratedFDerivWithin_of_isOpen j hpre h0L,
      iteratedFDerivWithin_of_isOpen j hv h0L, map_zero] at he
    rw [he]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hL : ‖L‖ ≤ u⁻¹ := by
      simpa [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le)] using
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ι → Amb n))
          (inv_nonneg.mpr hu.le)
    have hjnon : 0 ≤ r.factorial * (C * N) := (norm_nonneg _).trans hjg
    exact (mul_le_mul hjg (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) hjnon).trans_eq
      (by ring)

private theorem normalized_mem {n : ℕ} {v : Amb n} (hv : v ≠ 0) :
    normalizeVector v ∈ Metric.sphere (0 : Amb n) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, normalizeVector, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

open Classical in
private noncomputable def normalRead {ι : Type*} {n : ℕ} (q : Config ι n)
    (v : ι → Amb n) : Config ι n := fun x =>
  if hx : v x ≠ 0 then ⟨normalizeVector (v x), normalized_mem hx⟩ else q x

private theorem normalRead_sphere {ι : Type*} {n : ℕ} (q v : Config ι n) :
    normalRead q (ambientConfig v) = v := by
  funext x
  have hx : (v x : Amb n) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply Subtype.ext
  simp [normalRead, ambientConfig, normalizeVector, hx]

/-- A function given on spins, with compatible local ambient traces, has a global extension. -/
theorem global_patch_extension {ι : Type*} [Fintype ι] {n r : ℕ}
    (q₀ : Config ι n) (F : Config ι n → ℝ)
    (hF : ∀ q : Config ι n, ∃ f : (ι → Amb n) → ℝ,
      (∀ p, f (ambientConfig p) = F p) ∧ ContDiffAt ℝ r f (ambientConfig q)) :
    ∃ G : (ι → Amb n) → ℝ, ContDiff ℝ r G ∧ ∀ p, G (ambientConfig p) = F p := by
  classical
  let U : Set (ι → Amb n) := {v | ∀ x, v x ≠ 0}
  have hU : IsOpen U := by
    have he : U = ⋂ x : ι, {v : ι → Amb n | v x ≠ 0} := by
      ext v
      simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun x => isClosed_singleton.isOpen_compl.preimage
      (continuous_apply x)
  let H := F ∘ normalRead q₀
  have hr (q : Config ι n) : ambientConfig q ∈ U := fun x =>
    norm_ne_zero_iff.mp (by simp [ambientConfig])
  have hC : ContDiffOn ℝ r H U := by
    intro v hv
    obtain ⟨f, hf, hfc⟩ := hF (normalRead q₀ v)
    let N (p : ι → Amb n) : ι → Amb n := fun x => normalizeVector (p x)
    have hn : ContDiffAt ℝ r N v := by
      apply contDiffAt_pi.mpr
      intro x
      have hx : ContDiffAt ℝ r (fun p : ι → Amb n => p x) v :=
        (contDiff_apply ℝ _ x).contDiffAt
      exact ((hx.norm ℝ (hv x)).inv (norm_ne_zero_iff.mpr (hv x))).smul hx
    have he (p : ι → Amb n) (hp : p ∈ U) : ambientConfig (normalRead q₀ p) = N p := by
      funext x
      simp only [normalRead, ambientConfig, dite_eq_left (hp x), N]
    have hfc' : ContDiffAt ℝ r f (N v) := (he v hv) ▸ hfc
    have hG : H =ᶠ[𝓝 v] f ∘ N := by
      filter_upwards [hU.mem_nhds hv] with p hp
      simp only [Function.comp_apply, H, ← he p hp, hf]
    exact ((hfc'.comp v hn).congr_of_eventuallyEq hG).contDiffWithinAt
  obtain ⟨G, hG, htrace⟩ := SpinExtension.proof n (r : ENat) U H hU hr hC
  refine ⟨G, hG, fun p => ?_⟩
  simpa only [H, Function.comp_apply, normalRead_sphere] using (htrace p).eq_of_nhds

end SigmaModel.SpinSmoothing
