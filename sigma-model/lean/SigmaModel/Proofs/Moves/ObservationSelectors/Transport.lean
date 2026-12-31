module

public import SigmaModel.Proofs.Moves.MeanTransport.Transport
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Compact.LocalCentres.FoldedSegment

/-!
# Observation transport for CompactObservationSelectors
P2:L1710–1714, L1722.

Transport is evaluated between the block means of the two fine fields. Its inverse exchanges
the fields, and an unchanged fine block gives the identity on its observation.
-/

public section

namespace SigmaModel.CompactObservationSelectors

open SigmaModel.Compact

noncomputable section

/-- Smooth orthogonal mean transport with its inverse and equivariance laws. -/
structure MeanTransport (n : ℕ) where
  T : Amb n × Amb n → Amb n →L[ℝ] Amb n
  smooth : ContDiff ℝ (⊤ : ℕ∞) T
  norm_map : ∀ m m' v, ‖T (m, m') v‖ = ‖v‖
  diagonal : ∀ m, T (m, m) = ContinuousLinearMap.id ℝ (Amb n)
  back : ∀ m m' v, T (m', m) (T (m, m') v) = v
  map_hat : ∀ m m' : Amb n, 1 / 2 ≤ ‖m‖ → 1 / 2 ≤ ‖m'‖ →
    ‖hat m - hat m'‖ ≤ 1 / 4 → T (m, m') (hat m) = hat m'
  equivariant : ∀ (a : Amb n ≃ₗᵢ[ℝ] Amb n) m m' v, T (a m, a m') (a v) = a (T (m, m') v)

theorem meanTransport_nonempty {n : ℕ} (hn : 3 ≤ n) : Nonempty (MeanTransport n) := by
  obtain ⟨T, h₁, h₂, h₃, h₄, h₅, h₆⟩ := CompactMeanTransport.proof n hn
  exact ⟨⟨T, h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

namespace MeanTransport

variable {n : ℕ} (M : MeanTransport n)

/-- Mean transport on the spin sphere. -/
@[expose] def spin (m m' : Amb n) : Sph n ≃ Sph n where
  toFun v := ⟨M.T (m, m') v, mem_sphere_zero_iff_norm.mpr
    ((M.norm_map m m' v).trans (norm_eq_of_mem_sphere v))⟩
  invFun v := ⟨M.T (m', m) v, mem_sphere_zero_iff_norm.mpr
    ((M.norm_map m' m v).trans (norm_eq_of_mem_sphere v))⟩
  left_inv v := Subtype.ext (M.back m m' v)
  right_inv v := Subtype.ext (M.back m' m v)

theorem spin_coe (m m' : Amb n) (v : Sph n) :
    (M.spin m m' v : Amb n) = M.T (m, m') v := rfl

theorem spin_symm (m m' : Amb n) : (M.spin m m').symm = M.spin m' m := by
  ext v
  rfl

theorem spin_self (m : Amb n) (v : Sph n) : M.spin m m v = v := by
  apply Subtype.ext
  rw [M.spin_coe, M.diagonal, ContinuousLinearMap.id_apply]

theorem spin_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) (m m' : Amb n) (v : Sph n) :
    M.spin (a m) (a m') (rotSpin a v) = rotSpin a (M.spin m m' v) := by
  apply Subtype.ext
  simpa only [spin_coe, rotSpin] using M.equivariant a m m' v

variable {g : Grid} (φ : ℝ → ℝ)

/-- The observation map for a pair of fine-spin fields. -/
@[expose] def carry (q q' : Config g.X n) : Config g.Y n ≃ Config g.Y n :=
  Equiv.piCongrRight fun Y => M.spin (g.mean φ q Y) (g.mean φ q' Y)

theorem carry_apply (q q' : Config g.X n) (V : Config g.Y n) (Y : g.Y) :
    M.carry φ q q' V Y = M.spin (g.mean φ q Y) (g.mean φ q' Y) (V Y) := rfl

theorem carry_symm (q q' : Config g.X n) :
    (M.carry φ q q').symm = M.carry φ q' q := by
  ext V Y
  rfl

theorem mean_eq_of_block {q q' : Config g.X n} {Y : g.Y}
    (h : ∀ x, g.index x = Y → q x = q' x) :
    g.mean φ q Y = g.mean φ q' Y := by
  unfold Grid.mean
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g.index x = Y
  · rw [h x hx]
  · have hz : g.Q φ Y x = 0 := by simp [Grid.Q, Grid.raw, hx]
    simp [hz]

theorem carry_eq_of_block {q q' : Config g.X n} {V : Config g.Y n} {Y : g.Y}
    (h : ∀ x, g.index x = Y → q x = q' x) :
    M.carry φ q q' V Y = V Y := by
  rw [M.carry_apply, mean_eq_of_block φ h, M.spin_self]

private theorem mean_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config g.X n) (Y : g.Y) :
    g.mean φ (rotConfig a q) Y = a (g.mean φ q Y) := by
  simp only [Grid.mean, map_sum, map_smul, rotConfig, rotSpin]

theorem carry_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) (q q' : Config g.X n) (V : Config g.Y n) :
    M.carry φ (rotConfig a q) (rotConfig a q') (rotConfig a V) =
      rotConfig a (M.carry φ q q' V) := by
  funext Y
  simp only [M.carry_apply, mean_rot, rotConfig, M.spin_rot]

/-- Wherever the mean transport carries the unit means, it preserves the noise chord. -/
theorem noiseChord_carry (q q' : Config g.X n) (V : Config g.Y n) (Y : g.Y)
    (h : 1 / 2 ≤ ‖g.mean φ q Y‖) (h' : 1 / 2 ≤ ‖g.mean φ q' Y‖)
    (hd : ‖hat (g.mean φ q Y) - hat (g.mean φ q' Y)‖ ≤ 1 / 4) :
    g.noiseChord φ q' (M.carry φ q q' V) Y = g.noiseChord φ q V Y := by
  unfold Grid.noiseChord
  rw [M.carry_apply, M.spin_coe, ← M.map_hat _ _ h h' hd, ← map_sub, M.norm_map]

theorem mean_displacement (hφ : IsBump φ) (q q' : Config g.X n) (Y : g.Y)
    {u : ℝ} (hu : 0 ≤ u) (h : ∀ x, ‖(q x : Amb n) - q' x‖ ≤ u) :
    ‖g.mean φ q Y - g.mean φ q' Y‖ ≤ u := by
  unfold Grid.mean
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, g.Q φ Y x * u := by
      apply Finset.sum_le_sum
      intro x _
      have hQ := CompactMargins.Q_nonneg g hφ Y x
      rw [norm_smul, Real.norm_of_nonneg hQ]
      exact mul_le_mul_of_nonneg_left (h x) hQ
    _ ≤ u := by
      rw [← Finset.sum_mul]
      simp only [Grid.Q, ← Finset.sum_div]
      by_cases hs : ∑ z : g.X, g.raw φ Y z = 0
      · simpa [hs] using hu
      · rw [div_self hs, one_mul]

/-- Add observation transport to an invertible fine-spin map. -/
@[expose] def lift (f : Config g.X n ≃ Config g.X n) :
    (Config g.X n × Config g.Y n) ≃ (Config g.X n × Config g.Y n) :=
  triangular f fun q => M.carry φ q (f q)

theorem lift_apply (f : Config g.X n ≃ Config g.X n)
    (r : Config g.X n × Config g.Y n) :
    M.lift φ f r = (f r.1, M.carry φ r.1 (f r.1) r.2) := rfl

theorem lift_symm (f : Config g.X n ≃ Config g.X n) :
    (M.lift φ f).symm = M.lift φ f.symm := by
  ext1 r
  change (f.symm r.1, (M.carry φ (f.symm r.1) (f (f.symm r.1))).symm r.2) = _
  rw [Equiv.apply_symm_apply, M.carry_symm, M.lift_apply]

theorem lift_refl : M.lift φ (Equiv.refl (Config g.X n)) = Equiv.refl _ := by
  ext1 r
  rw [M.lift_apply]
  refine Prod.ext rfl (funext fun Y => ?_)
  exact M.carry_eq_of_block φ fun _ _ => rfl

theorem lift_blockwise (f : Config g.X n ≃ Config g.X n)
    (hf : ∀ q q' x, q x = q' x → f q x = f q' x) : Blockwise g.index id (M.lift φ f) := by
  intro Y r r' hq hV
  refine ⟨fun x hx => hf _ _ _ (hq x hx), ?_⟩
  intro Z hZ
  change Z = Y at hZ
  subst Z
  simp only [M.lift_apply, M.carry_apply]
  rw [mean_eq_of_block φ hq,
    mean_eq_of_block φ (fun x hx => hf _ _ _ (hq x hx)), hV Y rfl]

theorem lift_fixed (f : Config g.X n ≃ Config g.X n)
    {S : Finset g.Y} (hf : ∀ q x, g.index x ∉ S → f q x = q x)
    (r : Config g.X n × Config g.Y n) {Y : g.Y} (hY : Y ∉ S) :
    (M.lift φ f r).2 Y = r.2 Y :=
  M.carry_eq_of_block φ fun x hx => (hf r.1 x (hx ▸ hY)).symm

theorem noiseChord_lift (hφ : IsBump φ) {f : Config g.X n ≃ Config g.X n}
    {r : Config g.X n × Config g.Y n}
    (hmean : ∀ Y, 3 / 4 < ‖g.mean φ r.1 Y‖)
    (hmean' : ∀ Y, 3 / 4 < ‖g.mean φ (f r.1) Y‖)
    (hdisp : ∀ x, ‖(f r.1 x : Amb n) - r.1 x‖ ≤ 1 / 8) (Y : g.Y) :
    g.noiseChord φ (M.lift φ f r).1 (M.lift φ f r).2 Y = g.noiseChord φ r.1 r.2 Y := by
  rw [M.lift_apply]
  have h : 1 / 2 ≤ ‖g.mean φ r.1 Y‖ := by linarith [hmean Y]
  have h' : 1 / 2 ≤ ‖g.mean φ (f r.1) Y‖ := by linarith [hmean' Y]
  refine M.noiseChord_carry φ _ _ _ _ h h' ?_
  have hM := mean_displacement φ hφ (f r.1) r.1 Y (by norm_num) hdisp
  rw [norm_sub_rev] at hM
  have hhat := CompactLocalCentres.hat_lipschitz_half _ _ h h'
  linarith

/-- Exact preservation of the noise chords removes the two observation terms from
the incoming energy increment. -/
theorem incoming_increment_eq_spin {r r' : Config g.X n × Config g.Y n}
    (d : Tests) (U : Config g.X n → ℝ)
    (h : ∀ Y, g.noiseChord φ r'.1 r'.2 Y = g.noiseChord φ r.1 r.2 Y) :
    g.Aincoming φ d U r' - g.Aincoming φ d U r =
      spinEnergy d U r'.1 - spinEnergy d U r.1 := by
  simp only [Grid.Aincoming, Grid.Wzero, Grid.Nzero, spinEnergy, h]
  ring

end MeanTransport

end
end SigmaModel.CompactObservationSelectors
