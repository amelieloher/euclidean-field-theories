module

public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Symmetry of a minimum under paired site permutations (P2:L1078–1082)

The scalar Hessian identifies the precision at alignment. Invariance of the
energy and averaging weights therefore gives invariance of prediction and
of the unique moving-coordinate minimum.
-/

public section

open SigmaModel.Compact
open Set Filter
open scoped Topology Matrix

namespace SigmaModel.CompactLocalCentres

private theorem pullback_equiv_jet {X E : Type*} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ}
    (e : X ≃ X) (U : Config X n → E) (D : Set (Config X n)) (hD : IsOpen D)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart D))
    (q : Config X n) (hq : q ∘ e ∈ D) (I : Fin m → X) (v : Fin m → Amb n) :
    jet (fun q : Config X n => U (q ∘ e)) q I v =
      jet U (q ∘ e) (e.symm ∘ I) v := by
  rw [jet_pullback e U D hD hU q hq]
  have heq : Fintype.piFinset (fun j => Finset.univ.filter (fun y => e y = I j)) =
      {e.symm ∘ I} := by
    ext J
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    rw [funext_iff]
    exact forall_congr' fun j => ⟨fun h => e.injective (by simpa using h),
      fun h => by rw [h]; simp⟩
  rw [heq, Finset.sum_singleton]

private theorem invariant_jet {X E : Type*} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ}
    (e : X ≃ X) (U : Config X n → E) (D : Set (Config X n)) (hD : IsOpen D)
    (hInv : ∀ q ∈ D, U (q ∘ e) = U q)
    (q : Config X n) (hq : q ∈ D) (I : Fin m → X) (v : Fin m → Amb n) :
    jet (fun q : Config X n => U (q ∘ e)) q I v = jet U q I v := by
  have hq' := ambientChart_coe D q hq
  have he : normalizedExtension (fun q : Config X n => U (q ∘ e)) =ᶠ[
      𝓝 (fun x => (q x : Amb n))] normalizedExtension U := by
    filter_upwards [(isOpen_ambientChart D hD).mem_nhds hq'] with w hw
    obtain ⟨h, hread⟩ := hw
    rw [normalizedExtension, normalizedExtension, dite_eq_left h, dite_eq_left h]
    exact hInv _ hread
  unfold jet
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]

theorem scalarHessian_permute {R n : ℕ} [NeZero R] (hn : 3 ≤ n)
    {τ C rate : ℝ} (hτ : 0 < τ)
    (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (hU : IsRegularEnergy τ C rate U) (hK : IsScalarHessian U K)
    (e : Site R R ≃ Site R R)
    (hInv : ∀ q ∈ chart τ, U (q ∘ e) = U q) :
    K.submatrix e e = K := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let pole : Sph n := ⟨EuclideanSpace.single a (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
    norm_num⟩
  let u : Bg.SpinTangent pole := ⟨EuclideanSpace.single b (1 : ℝ), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [pole, EuclideanSpace.inner_single_left, EuclideanSpace.single, a, b]⟩
  have hu : inner ℝ (u : Amb n) (u : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖EuclideanSpace.single b (1 : ℝ)‖ ^ 2 = 1
    rw [PiLp.norm_single]
    norm_num
  let q : Config (Site R R) n := fun _ => pole
  have hq : q ∈ chart τ := fun f => by simpa [chord, q] using hτ
  have hqe : q ∘ e = q := rfl
  ext x y
  let I : Fin 2 → Site R R := ![e x, e y]
  let v : Fin 2 → Amb n := ![(u : Amb n), (u : Amb n)]
  have h₁ := invariant_jet e U (chart τ) (isOpen_chart τ) hInv q hq I v
  have h₂ := pullback_equiv_jet e U (chart τ) (isOpen_chart τ) hU.1 q
    (hqe.symm ▸ hq) I v
  have hI : e.symm ∘ I = ![x, y] := by
    funext i
    fin_cases i <;> simp [I]
  rw [h₁, hqe, hI] at h₂
  change jet U q ![e x, e y] v = jet U q ![x, y] v at h₂
  change K (e x) (e y) = K x y
  simpa only [q, v, hK pole (e x) (e y) u u, hK pole x y u u, hu, mul_one]
    using h₂

variable (g : Grid)

theorem prediction_permute (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (e : g.X ≃ g.X) (f : g.Y ≃ g.Y)
    (hK : K.submatrix e e = K) (hQ : (g.Q φ).submatrix f e = g.Q φ)
    (hleft : g.C φ K * g.A φ K = 1) (hright : g.A φ K * g.C φ K = 1) :
    (g.P φ K).submatrix e f = g.P φ K := by
  have hQt : (g.Q φ).transpose.submatrix e f = (g.Q φ).transpose := by
    exact congrArg Matrix.transpose hQ
  have hA : (g.A φ K).submatrix e e = g.A φ K := by
    unfold Grid.A
    change (K.submatrix e e) + ((g.Q φ).transpose * g.Q φ).submatrix e e = _
    rw [← Matrix.submatrix_mul_equiv _ _ _ f _, hK, hQt, hQ]
  have hC : (g.C φ K).submatrix e e = g.C φ K := by
    have h : (g.C φ K).submatrix e e * g.A φ K = 1 := by
      rw [← hA, Matrix.submatrix_mul_equiv, hleft, Matrix.submatrix_one_equiv]
    calc
      _ = (g.C φ K).submatrix e e * (g.A φ K * g.C φ K) := by rw [hright, mul_one]
      _ = _ := by rw [← mul_assoc, h, one_mul]
  unfold Grid.P
  rw [← Matrix.submatrix_mul_equiv _ _ _ e _, hC, hQt]

theorem T_permute {n : ℕ} (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (e : g.X ≃ g.X) (f : g.Y ≃ g.Y)
    (hP : (g.P φ K).submatrix e f = g.P φ K)
    (V : Config g.Y n) (x : g.X) :
    g.T φ K (V ∘ f) x = g.T φ K V (e x) := by
  unfold Grid.T Grid.predict
  congr 1
  apply Fintype.sum_equiv f
  intro Y
  have h := congrFun (congrFun hP x) Y
  change g.P φ K (e x) (f Y) = g.P φ K x Y at h
  simp [h]

theorem Wzero_permute {n : ℕ} (φ : ℝ → ℝ)
    (e : g.X ≃ g.X) (f : g.Y ≃ g.Y)
    (hQ : (g.Q φ).submatrix f e = g.Q φ)
    (V : Config g.Y n) (q : Config g.X n) :
    g.Wzero φ (q ∘ e) (V ∘ f) = g.Wzero φ q V := by
  have hmean (Y : g.Y) : g.mean φ (q ∘ e) Y = g.mean φ q (f Y) := by
    unfold Grid.mean
    apply Fintype.sum_equiv e
    intro x
    have h := congrFun (congrFun hQ Y) x
    change g.Q φ (f Y) (e x) = g.Q φ Y x at h
    simp [h]
  unfold Grid.Wzero Grid.noiseChord
  exact Fintype.sum_equiv f _ _ (fun Y => by rw [hmean]; rfl)

theorem W_permute {n : ℕ} (φ : ℝ → ℝ) (I : Incoming g n)
    {τ b : ℝ} (hτ : 0 < τ)
    (e : g.X ≃ g.X) (f : g.Y ≃ g.Y)
    (hQ : (g.Q φ).submatrix f e = g.Q φ)
    (hInv : ∀ q ∈ chart τ, I.U (q ∘ e) = I.U q)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (V : Config g.Y n) (hV : V ∈ chart (8 * τ))
    (T : Config g.X n) (hT : ∀ x, (T x : Amb n) = g.T φ I.K V x)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) :
    g.W φ b I.U (V ∘ f) (T := T ∘ e) (fun x => z (e x)) = g.W φ b I.U V z := by
  obtain ⟨q, hq, hchart, _⟩ := (hdom V hV).2 T hT z hz
  have hq' : (fun x => ((q ∘ e) x : Amb n)) =
      movingChart (T := T ∘ e) (fun x => z (e x)) := funext fun x => hq (e x)
  have hq'' : (fun x => (q x : Amb n)) = movingChart z := funext hq
  unfold Grid.W
  rw [← hq', ← hq'', normalizedExtension_coe, normalizedExtension_coe,
    Wzero_permute g φ e f hQ, hInv q (fun e => (hchart e).trans (by linarith))]
  congr 1
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem tangent_permute_surjective {n : ℕ} (T : Config g.X n) (e : g.X ≃ g.X) :
    Function.Surjective (fun z : TangentCoords T =>
      (fun x => z (e x) : TangentCoords (T ∘ e))) := by
  intro z
  let w : TangentCoords T := fun x => ⟨z (e.symm x), by
    have h := (z (e.symm x)).property
    change (z (e.symm x) : Amb n) ∈ Bg.SpinTangent (T ((e (e.symm x)))) at h
    simpa only [e.apply_symm_apply] using h⟩
  refine ⟨w, ?_⟩
  funext x
  apply Subtype.ext
  change (z (e.symm (e x)) : Amb n) = (z x : Amb n)
  exact congrArg (fun x => (z x : Amb n)) (e.symm_apply_apply x)

theorem minimum_permute {n : ℕ} (φ : ℝ → ℝ) (I : Incoming g n)
    {τ b : ℝ} (hτ : 0 < τ)
    (e : g.X ≃ g.X) (f : g.Y ≃ g.Y)
    (hP : (g.P φ I.K).submatrix e f = g.P φ I.K)
    (hQ : (g.Q φ).submatrix f e = g.Q φ)
    (hInv : ∀ q ∈ chart τ, I.U (q ∘ e) = I.U q)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (V : Config g.Y n) (hV : V ∈ chart (8 * τ))
    (S : Config g.X n) (hS : g.IsMinimum φ b τ I.K I.U V S) :
    g.IsMinimum φ b τ I.K I.U (V ∘ f) (S ∘ e) := by
  obtain ⟨T, hT, z, hz, hS, hmin⟩ := hS
  refine ⟨T ∘ e, ?_, fun x => z (e x), fun x => hz (e x), fun x => hS (e x), ?_⟩
  · intro x
    rw [T_permute g φ I.K e f hP]
    exact hT (e x)
  · intro z' hz'
    obtain ⟨w, rfl⟩ := tangent_permute_surjective g T e z'
    have hw : ∀ x, ‖w x‖ ≤ τ / 32 := by
      intro x
      have h := hz' (e.symm x)
      change ‖(w (e (e.symm x)) : Amb n)‖ ≤ τ / 32 at h
      change ‖(w x : Amb n)‖ ≤ τ / 32
      exact (congrArg (fun x => ‖(w x : Amb n)‖) (e.apply_symm_apply x)) ▸ h
    rw [W_permute g φ I hτ e f hQ hInv hdom V hV T hT z hz,
      W_permute g φ I hτ e f hQ hInv hdom V hV T hT w hw]
    exact hmin w hw

theorem minimumFamily_permute {n : ℕ} (φ : ℝ → ℝ) (I : Incoming g n)
    {τ b : ℝ} (hτ : 0 < τ)
    (e : g.X ≃ g.X) (f : g.Y ≃ g.Y)
    (hP : (g.P φ I.K).submatrix e f = g.P φ I.K)
    (hQ : (g.Q φ).submatrix f e = g.Q φ)
    (hInv : ∀ q ∈ chart τ, I.U (q ∘ e) = I.U q)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (Sstar : Config g.Y n → Config g.X n) (hmin : g.MinimumFamily φ b τ I Sstar)
    (huniq : ∀ V ∈ chart (8 * τ), ∀ S,
      g.IsMinimum φ b τ I.K I.U V S → S = Sstar V)
    (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) (hV' : V ∘ f ∈ chart (8 * τ)) :
    Sstar (V ∘ f) = Sstar V ∘ e :=
  (huniq _ hV' _ (minimum_permute g φ I hτ e f hP hQ hInv hdom V hV _
    (hmin V hV))).symm

end SigmaModel.CompactLocalCentres

