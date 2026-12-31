module

public import SigmaModel.Proofs.Compact.Minimum.AlignmentForce

/-!
# Cubic force and zero differential at aligned parameters,
P2:L1039–1043, L1051.
-/

public section

open scoped ENat Topology

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {b τ r E : ℝ} {I : Incoming g n}

/-- The force estimate on smaller charts, with their own large-b threshold. -/
structure AlignmentSetup (g : Grid) (φ : ℝ → ℝ) (I : Incoming g n) where
  δ : ℝ
  δ_pos : 0 < δ
  D : ℝ
  D_pos : 0 < D
  cubic : ∀ s : ℝ, 0 < s → s ≤ δ → ∀ V ∈ chart (8 * s),
    ∀ T : Config g.X n, (∀ x, (T x : Amb n) = g.T φ I.K V x) →
    ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
      |fderiv ℝ (g.W φ (s ^ 2)⁻¹ I.U V) 0 (Pi.single x v)| ≤ D * s ^ 3

theorem regularEnergy_restrict {R n : ℕ} [NeZero R] {s τ C a : ℝ}
    (hs : s ≤ τ) (U : Config (Site R R) n → ℝ) (h : IsRegularEnergy τ C a U) :
    IsRegularEnergy s C a U := by
  have hsub : chart (n := n) (R := R) s ⊆ chart τ :=
    fun q hq e => (hq e).trans_le hs
  refine ⟨h.1.mono ?_, ?_, ?_, ?_⟩
  · rintro v ⟨hv, h⟩
    exact ⟨hv, hsub h⟩
  · exact fun g q hq => h.2.1 g q (hsub hq)
  · exact fun q hq => h.2.2.1 q (hsub hq)
  · exact fun q hq q' hq' => h.2.2.2 q (hsub hq) q' (hsub hq')

theorem alignmentSetup_exists (τ C rate : ℝ) (hτ : 0 < τ)
    (g : Grid) (φ : ℝ → ℝ) (I : Incoming g n)
    (hU : IsRegularEnergy τ C rate I.U)
    (τd τf D : ℝ) (hd : 0 < τd) (hf : 0 < τf) (hD : 0 < D)
    (hforce : ∀ s : ℝ, 0 < s → s ≤ τf →
      IsRegularEnergy s C rate I.U → g.CoordinateDomain (n := n) φ I.K s →
      ∀ V ∈ chart (8 * s), ∀ T : Config g.X n,
      (∀ x, (T x : Amb n) = g.T φ I.K V x) →
      ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
        |fderiv ℝ (g.W φ (s ^ 2)⁻¹ I.U V) 0 (Pi.single x v)| ≤ D * s ^ 3)
    (hdom : ∀ s : ℝ, 0 < s → s ≤ τd → g.CoordinateDomain (n := n) φ I.K s) :
    Nonempty (AlignmentSetup g φ I) := by
  let δ := min τ (min τd τf)
  refine ⟨⟨δ, lt_min hτ (lt_min hd hf), D, hD, ?_⟩⟩
  intro s hs hsδ
  exact hforce s hs (hsδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (regularEnergy_restrict (hsδ.trans (min_le_left _ _)) I.U hU)
    (hdom s hs (hsδ.trans ((min_le_right _ _).trans (min_le_left _ _))))

theorem force_at_constant (F : FamilyData g φ b τ I r E)
    (P : ParameterSetup g φ τ r I) (A : AlignmentSetup g φ I) (e : Sph n) :
    jointForce g φ I.K I.U b (0, flattenArray (fun _ : g.Y => (e : Amb n))) = 0 := by
  let V : Config g.Y n := fun _ => e
  have hV : V ∈ chart (8 * τ) := by
    intro f
    simp [V, chord, P.τ_pos]
  let p := flattenArray (fun Y => (V Y : Amb n))
  have hp : p ∈ parameterDomain g τ := parameter_encode_mem g τ V hV
  have he : parameterSpin g τ p hp = V := parameter_encode_spin g τ V hV
  let f := jointForce g φ I.K I.U b (0, p)
  change f = 0
  by_contra hf
  have hAD := A.D_pos
  have hnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let s := min A.δ (min 1 (‖f‖ / (2 * A.D)))
  have hs : 0 < s := lt_min A.δ_pos (lt_min (by norm_num) (by positivity))
  have hsδ : s ≤ A.δ := min_le_left _ _
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsf : s ≤ ‖f‖ / (2 * A.D) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hc : parameterSpin g τ p hp ∈ chart (8 * s) := by
    rw [he]
    intro f
    simp [V, chord, hs]
  have hh := force_zero_bound F P p hp (s ^ 2)⁻¹ (A.D * s ^ 3) (by positivity)
    (A.cubic s hs hsδ _ hc)
  have hh' : ‖f‖ ≤ A.D * s ^ 3 := hh
  have hs3 : s ^ 3 ≤ s := by nlinarith [mul_le_mul_of_nonneg_left hs1 (sq_nonneg s)]
  have hh'' := mul_le_mul_of_nonneg_left hs3 A.D_pos.le
  have hh''' := (le_div_iff₀ (by positivity : 0 < 2 * A.D)).mp hsf
  linarith

theorem force_derivative_at_constant (F : FamilyData g φ b τ I r E)
    (P : ParameterSetup g φ τ r I) (A : AlignmentSetup g φ I) (hn : 0 < n) (e : Sph n) :
    HasFDerivAt (fun p => jointForce g φ I.K I.U b (0, p))
      (0 : CoarseArray g n →L[ℝ] FineArray g n)
      (flattenArray (fun _ : g.Y => (e : Amb n))) := by
  let V : Config g.Y n := fun _ => e
  let p₀ := flattenArray (fun Y => (V Y : Amb n))
  have hV : V ∈ chart (8 * τ) := by
    intro f
    simp [V, chord, P.τ_pos]
  have hp₀ := parameter_encode_mem g τ V hV
  have hzero : jointForce g φ I.K I.U b (0, p₀) = 0 := force_at_constant F P A e
  rw [hasFDerivAt_iff_isLittleO]
  simp only [zero_apply, sub_zero]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have hAD := A.D_pos
  have hδ := A.δ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let d := min (A.δ / n) (Real.sqrt (ε / (A.D * (n : ℝ) ^ 3)))
  have hd : 0 < d := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [(parameterDomain_open g τ).mem_nhds hp₀, Metric.ball_mem_nhds p₀ hd]
    with p hp hpd
  change ‖jointForce g φ I.K I.U b (0, p) - jointForce g φ I.K I.U b (0, p₀)‖ ≤
    ε * ‖p - p₀‖
  rw [hzero, sub_zero]
  by_cases he : p = p₀
  · simp [he, hzero]
  have hdist : ‖p - p₀‖ < d := by simpa [dist_eq_norm] using Metric.mem_ball.mp hpd
  have hnorm : 0 < ‖p - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let s := n * ‖p - p₀‖
  have hs : 0 < s := by positivity
  have hsδ : s ≤ A.δ := by
    have h := hdist.le.trans (min_le_left (A.δ / n) _)
    have h' := (le_div_iff₀ hn').mp h
    simpa [s, mul_comm] using h'
  have hc : parameterSpin g τ p hp ∈ chart (8 * s) := by
    intro f
    exact (parameterSpin_chord_bound τ e p hp f).trans_lt (by dsimp [s, p₀, V] at *; nlinarith)
  have hforce := force_zero_bound F P p hp (s ^ 2)⁻¹ (A.D * s ^ 3) (by positivity)
    (A.cubic s hs hsδ _ hc)
  apply hforce.trans
  have hdist' := hdist.le.trans (min_le_right (A.δ / n) _)
  have hh := pow_le_pow_left₀ hnorm.le hdist' 2
  rw [Real.sq_sqrt (by positivity : 0 ≤ ε / (A.D * (n : ℝ) ^ 3))] at hh
  have h' := (le_div_iff₀ (by positivity : 0 < A.D * (n : ℝ) ^ 3)).mp hh
  calc
    _ = (‖p - p₀‖ ^ 2 * (A.D * (n : ℝ) ^ 3)) * ‖p - p₀‖ := by dsimp [s]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h' hnorm.le

end

end SigmaModel.CompactMinimumTools
