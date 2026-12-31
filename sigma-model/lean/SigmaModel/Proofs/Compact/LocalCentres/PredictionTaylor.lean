module

public import SigmaModel.Proofs.Compact.LocalCentres.Taylor
public import SigmaModel.Proofs.Compact.LocalCentres.Average
public import SigmaModel.Proofs.Compact.Quartic.Quadratic

/-!
# Taylor expansion of the normalized prediction (P2:L1084–1092)

The mass-one prediction has value equal to the aligned spin; its normalized
first derivative is the weighted tangent projection of the input directions.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic
open Set Filter
open scoped Topology

namespace SigmaModel.CompactLocalCentres

theorem prediction_const {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (hrow : ∀ x, ∑ Y, g.P φ K x Y = 1) (x : g.X) (e : Sph n) :
    g.predict φ K (fun _ => e) x = (e : Amb n) := by
  unfold Grid.predict
  rw [← Finset.sum_smul, hrow x, one_smul]

theorem T_const {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (hrow : ∀ x, ∑ Y, g.P φ K x Y = 1) (x : g.X) (e : Sph n) :
    g.T φ K (fun _ => e) x = (e : Amb n) := by
  rw [Grid.T, prediction_const g φ K hrow x e]
  have hn := e.property
  rw [Metric.mem_sphere, dist_zero_right] at hn
  simp [hat, hn]

theorem T_constant_jet {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (hrow : ∀ x, ∑ Y, g.P φ K x Y = 1) (x : g.X) (e : Sph n)
    (Y : g.Y) (v : Amb n) :
    jet (fun V => g.T φ K V x) (fun _ => e) ![Y] ![v] =
      g.P φ K x Y • tangentProjection e v := by
  let a : g.Y → Amb n := fun _ => (e : Amb n)
  let G (w : g.Y → Amb n) := ∑ Z, g.P φ K x Z • hat (w Z)
  have hne : ∀ᶠ w : g.Y → Amb n in 𝓝 a, ∀ Z, w Z ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro Z
    exact ((isClosed_singleton.isOpen_compl.preimage (continuous_apply Z)).mem_nhds
      (show a ∈ (fun w : g.Y → Amb n => w Z) ⁻¹' {0}ᶜ from spin_ne_zero e))
  have he : normalizedExtension (fun V => g.T φ K V x) =ᶠ[𝓝 a] hat ∘ G := by
    filter_upwards [hne] with w hw
    rw [normalizedExtension, dite_eq_left hw]
    rfl
  have hGa : G a = (e : Amb n) := by
    have hnorm := e.property
    rw [Metric.mem_sphere, dist_zero_right] at hnorm
    unfold G a
    simp only [hat, hnorm, inv_one, one_smul, ← Finset.sum_smul, hrow x]
  have hs (Z : g.Y) : DifferentiableAt ℝ (fun w : g.Y → Amb n => hat (w Z)) a := by
    change DifferentiableAt ℝ (hat ∘ (ContinuousLinearMap.proj Z : (g.Y → Amb n) →L[ℝ] Amb n)) a
    exact ((hat_ambient_smooth (spin_ne_zero e)).differentiableAt (by simp)).comp a
      (ContinuousLinearMap.proj Z : (g.Y → Amb n) →L[ℝ] Amb n).differentiableAt
  have hd (Z : g.Y) : fderiv ℝ (fun w : g.Y → Amb n => hat (w Z)) a =
      (tangentProjection e).comp (ContinuousLinearMap.proj Z) := by
    change fderiv ℝ (hat ∘ ⇑(ContinuousLinearMap.proj Z : (g.Y → Amb n) →L[ℝ] Amb n)) a = _
    rw [fderiv_comp a ((hat_ambient_smooth (spin_ne_zero e)).differentiableAt (by simp))
      (ContinuousLinearMap.proj Z : (g.Y → Amb n) →L[ℝ] Amb n).differentiableAt,
      ContinuousLinearMap.fderiv, show ContinuousLinearMap.proj Z a = (e : Amb n) from rfl,
      hat_fderiv_unit]
  have hG : DifferentiableAt ℝ G a :=
    DifferentiableAt.fun_sum fun Z _ => (hs Z).const_smul (g.P φ K x Z)
  have hGd : fderiv ℝ G a (Pi.single Y v) = g.P φ K x Y • tangentProjection e v := by
    unfold G
    have hdiff (Z : g.Y) : DifferentiableAt ℝ
        (fun w : g.Y → Amb n => g.P φ K x Z • hat (w Z)) a := (hs Z).const_smul (g.P φ K x Z)
    rw [fderiv_fun_sum (fun Z _ => hdiff Z), sum_apply]
    have hterm (Z : g.Y) :
        fderiv ℝ (fun w : g.Y → Amb n => g.P φ K x Z • hat (w Z)) a =
          g.P φ K x Z • (tangentProjection e).comp (ContinuousLinearMap.proj Z) := by
      rw [fderiv_fun_const_smul (hs Z), hd Z]
    simp_rw [hterm, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single Y]
    · simp
    · intro Z _ h
      rw [Pi.single_eq_of_ne h, map_zero, smul_zero]
    · simp
  unfold jet
  change iteratedFDeriv ℝ 1 (normalizedExtension (fun V => g.T φ K V x)) a _ = _
  rw [(he.iteratedFDeriv ℝ 1).eq_of_nhds, iteratedFDeriv_one_apply,
    fderiv_comp a ((hat_ambient_smooth (hGa.symm ▸ spin_ne_zero e)).differentiableAt (by simp)) hG,
    ContinuousLinearMap.comp_apply, hGa, hat_fderiv_unit]
  change tangentProjection e (fderiv ℝ G a (Pi.single Y v)) = _
  rw [hGd, map_smul]
  congr 1
  exact tangentProjection_tangent e ⟨_, tangentProjection_mem e v⟩

theorem normalizedPrediction_taylor (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
      (_hrow : ∀ x, ∑ Y, g.P φ K x Y = 1) (x : g.X) (e : Sph n) (V : Config g.Y n),
      ‖g.predict φ K V x - (e : Amb n)‖ ≤ 1 / 4 →
      ‖g.T φ K V x - ((e : Amb n) +
        ∑ Y, g.P φ K x Y • tangentProjection e ((V Y : Amb n) - e))‖ ≤
        C * ‖g.predict φ K V x - (e : Amb n)‖ ^ 2 := by
  obtain ⟨C, hC, hCbound⟩ := hat_outer_bound_range n 2 2
  refine ⟨C, hC, ?_⟩
  intro g φ K hrow x e V hz
  let z := g.predict φ K V x - (e : Amb n)
  have hnorm := e.property
  rw [Metric.mem_sphere, dist_zero_right] at hnorm
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 / 2 : ℝ) ≤ ‖(e : Amb n) + t • z‖ ∧ ‖(e : Amb n) + t • z‖ ≤ 2 := by
    have h₁ := norm_sub_norm_le (e : Amb n) ((e : Amb n) + t • z)
    rw [show (e : Amb n) - ((e : Amb n) + t • z) = -(t • z) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht.1, hnorm] at h₁
    have h₂ := norm_add_le (e : Amb n) (t • z)
    rw [hnorm, norm_smul, Real.norm_of_nonneg ht.1] at h₂
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  let U : Set (Amb n) := {0}ᶜ
  have ho : IsOpen U := isClosed_singleton.isOpen_compl
  have hU : ContDiffOn ℝ 2 hat U :=
    ho.contDiffOn_iff.mpr fun w hw => (hat_ambient_smooth hw).of_le (by simp)
  have ht := affineLine_taylor_bound hat U ho hU (e : Amb n) z
    (fun t ht => norm_ne_zero_iff.mp (by linarith [(hm t ht).1]))
    (C * ‖z‖ ^ 2) (fun t ht => by
      have hc := hCbound _ (hm t ht).1 (hm t ht).2 2 (by norm_num)
      simpa using ContinuousMultilinearMap.le_of_opNorm_le hc (fun _ : Fin 2 => z))
  have he : (e : Amb n) + z = g.predict φ K V x := by dsimp [z]; abel
  have hz' : z = ∑ Y, g.P φ K x Y • ((V Y : Amb n) - e) := by
    unfold z Grid.predict
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow x, one_smul]
  rw [he, hat_fderiv_unit, show hat (e : Amb n) = (e : Amb n) by simp [hat, hnorm]] at ht
  unfold Grid.T
  have hp : tangentProjection e z =
      ∑ Y, g.P φ K x Y • tangentProjection e ((V Y : Amb n) - e) := by
    rw [hz', map_sum]
    simp only [map_smul]
  rw [hp] at ht
  exact ht

end SigmaModel.CompactLocalCentres



