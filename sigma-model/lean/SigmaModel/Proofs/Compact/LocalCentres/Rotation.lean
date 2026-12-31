module

public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Equivariance of the unique minimum (P2:L997–1001, L1053, L1082)

Rotating both spin fields preserves the moving tangent ball and its cost.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalCentres

variable {n : ℕ}

@[simp] theorem hat_rotate (a : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) :
    hat (a v) = a (hat v) := by
  simp [hat]

@[simp] theorem chord_rotate {R : ℕ} (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config (Site R R) n) (e : Bond R) :
    chord (rotConfig a q) e = chord q e := by
  unfold chord rotConfig rotSpin
  simp only [← map_sub, LinearIsometryEquiv.norm_map]

theorem chart_rotate {R : ℕ} (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    {τ : ℝ} {q : Config (Site R R) n} (hq : q ∈ chart τ) :
    rotConfig a q ∈ chart τ := fun e => by simpa only [chord_rotate] using hq e

theorem T_rotate (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config g.Y n) (x : g.X) :
    g.T φ K (rotConfig a V) x = a (g.T φ K V x) := by
  unfold Grid.T Grid.predict rotConfig rotSpin
  rw [← hat_rotate]
  congr 1
  simp only [map_sum, map_smul]

theorem Wzero_rotate (g : Grid) (φ : ℝ → ℝ)
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config g.Y n) (q : Config g.X n) :
    g.Wzero φ (rotConfig a q) (rotConfig a V) = g.Wzero φ q V := by
  unfold Grid.Wzero Grid.noiseChord
  have hmean (Y : g.Y) : g.mean φ (rotConfig a q) Y = a (g.mean φ q Y) := by
    unfold Grid.mean rotConfig rotSpin
    simp only [map_sum, map_smul]
  simp only [hmean, hat_rotate, rotConfig, rotSpin,
    ← map_sub, LinearIsometryEquiv.norm_map]

/-- The rotated tangent vector, with its dependent tangent space. -/
@[expose] def rotateTangent (a : Amb n ≃ₗᵢ[ℝ] Amb n) (e : Sph n)
    (z : Bg.SpinTangent e) : Bg.SpinTangent (rotSpin a e) :=
  ⟨a (z : Amb n), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ (a (e : Amb n)) (a (z : Amb n)) = 0
    rw [a.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property⟩

@[simp] theorem norm_rotateTangent (a : Amb n ≃ₗᵢ[ℝ] Amb n) (e : Sph n)
    (z : Bg.SpinTangent e) : ‖rotateTangent a e z‖ = ‖z‖ := by
  change ‖a (z : Amb n)‖ = ‖(z : Amb n)‖
  exact a.norm_map _

theorem graph_rotate (a : Amb n ≃ₗᵢ[ℝ] Amb n) (e : Sph n)
    (z : Bg.SpinTangent e) :
    Bg.spinGraphChart (rotSpin a e) (rotateTangent a e z) =
      a (Bg.spinGraphChart e z) := by
  unfold Bg.spinGraphChart
  simp only [norm_rotateTangent, map_add, map_smul]
  rfl

private theorem rotateTangent_surjective (a : Amb n ≃ₗᵢ[ℝ] Amb n) (e : Sph n) :
    Function.Surjective (rotateTangent a e) := by
  intro z
  let w : Bg.SpinTangent e := ⟨a.symm (z : Amb n), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
    rw [← a.inner_map_map, a.apply_symm_apply]
    exact hz⟩
  refine ⟨w, Subtype.ext ?_⟩
  exact a.apply_symm_apply _

theorem W_rotate (g : Grid) (φ : ℝ → ℝ) (I : Incoming g n)
    {τ b C rate : ℝ} (hτ : 0 < τ) (hreg : IsRegularEnergy τ C rate I.U)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config g.Y n) (hV : V ∈ chart (8 * τ))
    (T : Config g.X n) (hT : ∀ x, (T x : Amb n) = g.T φ I.K V x)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) :
    g.W φ b I.U (rotConfig a V) (T := rotConfig a T)
      (fun x => rotateTangent a (T x) (z x)) =
      g.W φ b I.U V z := by
  have hInv := hreg.2.1 a
  obtain ⟨q, hq, hchart, _⟩ := (hdom V hV).2 T hT z hz
  have hq' : (fun x => (rotConfig a q x : Amb n)) =
      movingChart (T := rotConfig a T) (fun x => rotateTangent a (T x) (z x)) := by
    funext x
    change a (q x : Amb n) = _
    rw [hq x]
    exact (graph_rotate a (T x) (z x)).symm
  have hq'' : (fun x => (q x : Amb n)) = movingChart z := funext hq
  unfold Grid.W
  rw [← hq', ← hq'', normalizedExtension_coe, normalizedExtension_coe,
    Wzero_rotate, hInv q (fun e => (hchart e).trans (by linarith))]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  change Real.log (1 - ‖rotateTangent a (T x) (z x)‖ ^ 2) = _
  rw [norm_rotateTangent]

theorem minimum_rotate (g : Grid) (φ : ℝ → ℝ) (I : Incoming g n)
    {τ b C rate : ℝ} (hτ : 0 < τ) (hreg : IsRegularEnergy τ C rate I.U)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config g.Y n) (hV : V ∈ chart (8 * τ))
    (S : Config g.X n) (hS : g.IsMinimum φ b τ I.K I.U V S) :
    g.IsMinimum φ b τ I.K I.U (rotConfig a V) (rotConfig a S) := by
  obtain ⟨T, hT, z, hz, hS, hmin⟩ := hS
  refine ⟨rotConfig a T, ?_, fun x => rotateTangent a (T x) (z x),
    fun x => by change ‖rotateTangent a (T x) (z x)‖ ≤ τ / 32
                rw [norm_rotateTangent]; exact hz x, ?_, ?_⟩
  · intro x
    rw [T_rotate]
    change a (T x : Amb n) = _
    rw [hT x]
  · intro x
    change a (S x : Amb n) = _
    rw [hS x]
    exact (graph_rotate a (T x) (z x)).symm
  · intro z' hz'
    choose w hw using fun x => rotateTangent_surjective a (T x) (z' x)
    have hw' : ∀ x, ‖w x‖ ≤ τ / 32 := by
      intro x
      rw [← norm_rotateTangent a (T x), hw x]
      exact hz' x
    have heq : (fun x => rotateTangent a (T x) (w x)) = z' := funext hw
    rw [← heq]
    change g.W φ b I.U (rotConfig a V) (T := rotConfig a T) _ ≤
      g.W φ b I.U (rotConfig a V) (T := rotConfig a T) _
    rw [W_rotate g φ I hτ hreg hdom a V hV T hT z hz,
      W_rotate g φ I hτ hreg hdom a V hV T hT w hw']
    exact hmin w hw'

theorem minimumFamily_rotate (g : Grid) (φ : ℝ → ℝ) (I : Incoming g n)
    {τ b C rate : ℝ} (hτ : 0 < τ) (hreg : IsRegularEnergy τ C rate I.U)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (Sstar : Config g.Y n → Config g.X n) (hmin : g.MinimumFamily φ b τ I Sstar)
    (huniq : ∀ V ∈ chart (8 * τ), ∀ S,
      g.IsMinimum φ b τ I.K I.U V S → S = Sstar V)
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) :
    Sstar (rotConfig a V) = rotConfig a (Sstar V) :=
  (huniq _ (chart_rotate a hV) _
    (minimum_rotate g φ I hτ hreg hdom a V hV _ (hmin V hV))).symm

end SigmaModel.CompactLocalCentres
