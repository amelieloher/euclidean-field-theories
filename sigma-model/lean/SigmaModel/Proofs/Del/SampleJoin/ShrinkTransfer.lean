module

public import SigmaModel.Proofs.Del.SampleJoin.ShrinkChords
public import SigmaModel.Proofs.Del.SampleJoin.ShrinkJump
public import SigmaModel.Proofs.Del.SampleJoin.SamplingLevel
public import SigmaModel.Proofs.Del.SampleJoin.FlatWindow
public import SigmaModel.Proofs.Del.SampleJoin.ChainTransfer

/-!
# Transferring the logarithmic shrink and jump in DelSampleJoin

Use the normalized D4 comparison for the energy and the unit-profile
derivative bound for the margins throughout the shrink, P2:L4511–4517.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Set

@[expose] def ShrinkRule {L : ℕ} (rules : Rules 3 L) (ψ : ℝ → ℝ) (frame : Sph 3 → Sph 3)
    (e b C D s₀ b₀ K : ℝ) : Prop :=
  ∀ (J : SamplingLevel rules), b₀ ≤ J.stiffness →
  ∀ s ≥ s₀, ∀ S ≥ s, 100000 * (2 * D + 7) * S < J.side →
  ∀ {o p : Site J.side J.side} {r h δ : ℝ}, ∀ W : PatchWindow rules.t o r h δ,
  b + 2 * δ ≤ min rules.t.τ rules.t.ε → 2 * δ ≤ s ^ (-4 : ℝ) → 0 < δ →
  ∀ (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (flat : Spins J.side 3),
  let F := ball p (Nat.ceil (100 * (2 * D + 12) * S))
  let P := pathBall o r h
  let faces := Finset.univ.filter (fun x => testSquare D s x ⊆ P)
  F ⊆ P → (∀ x ∈ F, (flat x : Amb 3) = O (EuclideanSpace.single 2 1)) →
  (∀ x ∉ F, 2 * (D * S) ≤ ‖faceOffset p x‖) →
  testSquare D s p ⊆ F → p ∈ F → baseSite D s p ∈ testSquare D s p →
  agreesOff P W.base flat →
  chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h)) b flat →
  ∀ M eps : ℝ, J.energy flat ≤ M - 4 * Real.pi + 5 * eps →
  J.energy flat ≤ M + 4 * eps →
  J.energy flat + (4 * Real.pi + C / D ^ 2 + e) ≤ M + 4 * eps →
  ChainWithin
    (fun x => agreesOff P W.base x ∧ marginAt rules.t P δ x ∧ J.energy x ≤ M + 4 * eps)
    (fun len a b => compactArc rules.t P J.energy (M + 4 * eps) δ len a b ∨
      profileJump ψ D s frame faces J.energy M eps δ a b)
    2 (Real.pi / 2 * (K * |Real.log s - Real.log S| + 1))
    (profileSample ψ D S p A O flat) flat

theorem shrink_transfer (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid)
    {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {frame : Sph 3 → Sph 3}
    (hframe : Del.IsFrame frame) {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    ∃ C > (0 : ℝ), ∀ D ≥ (1 : ℝ), ∃ s₀ b₀ K : ℝ, 1 ≤ s₀ ∧ 1 ≤ b₀ ∧ 0 < K ∧
      ShrinkRule rules ψ frame e b C D s₀ b₀ K := by
  obtain ⟨C, hC, hinc⟩ := sampled_profile_energy increment hψ
  refine ⟨C, hC, fun D hD => ?_⟩
  obtain ⟨h₀, b₀, hh₀, hb₀, henergy⟩ := hinc hrules D hD e he
  obtain ⟨B, hB, _, _, _, hu⟩ := unitProfile_bounds hψ hD (bufferRadius (2 * D + 2))
  let s₀ := max 1 (max h₀⁻¹ (B / b))
  have hs₀ : 1 ≤ s₀ := le_max_left _ _
  obtain ⟨K, hK, hchain⟩ := shrink_then_jump hψ hD hframe
  refine ⟨s₀, b₀, K, hs₀, hb₀, hK, ?_⟩
  intro J hJ s hs S hS hperiod o p r h δ W hguard hδs hδ A O flat F P faces
    hFP hflat hout htest hp hbase hoff hch M eps hlow hfc hcap
  have hm (v : Spins J.side 3) (hvoff : agreesOff P W.base v)
      (hv : chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h)) b v) :
      marginAt rules.t P δ v :=
    marginAt_of_chordWindow W.c_nonneg W.base_energy W.base_threshold hguard hvoff
      (fun e he => hv e (ball_subset_of_le W.cutoff_window he))
  have hflatMargin := hm flat hoff hch
  have hdata (u : ℝ) (hu' : u ∈ Icc s S) :
      marginAt rules.t P δ (profileSample ψ D u p A O flat) ∧
        J.energy (profileSample ψ D u p A O flat) ≤ M + 4 * eps := by
    have hmin := hs.trans hu'.1
    have hu1 : 1 ≤ u := hs₀.trans hmin
    have hup : 0 < u := zero_lt_one.trans_le hu1
    have hmesh : 0 < u⁻¹ := inv_pos.mpr hup
    have hmesh₁ := inv_le_one_of_one_le₀ hu1
    have hnear : ‖u⁻¹ • faceSite (0, 0)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hmesh.le]
      exact ((mul_le_mul_of_nonneg_left norm_faceSite_zero_le hmesh.le).trans_eq
        (mul_one _)).trans hmesh₁
    have hperiod' : 100000 * (2 * D + 7) / u⁻¹ < J.side := by
      rw [div_inv_eq_mul]
      exact (mul_le_mul_of_nonneg_left hu'.2 (by positivity)).trans_lt hperiod
    have hread : ball p (Nat.ceil (100 * (2 * D + 12) / u⁻¹)) ⊆ F := by
      apply ball_subset_of_le
      rw [div_inv_eq_mul]
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hu'.2 (by positivity))
    have hlocal := localProfileSample_profileSample hψ hD hu1 p A O flat
      (fun x hx => hflat x (hread (by simpa only [add_assoc, show (2 : ℝ) + 10 = 12 by norm_num]
        using hx)))
    obtain ⟨hreg, _, hder, _⟩ := hu A O _ hnear
    have hvf : agreesOff P W.base (profileSample ψ D u p A O flat) := by
      intro x hx
      rw [profileSample_apply_off ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hu'.2 (by linarith : 0 ≤ D)) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (hout x (fun hy => hx (hFP hy))))]
      exact hoff x hx
    have hBh : B * u⁻¹ ≤ b := by
      have hBbu : B / b ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hmin
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hup).mpr (by linarith [(div_le_iff₀ hb).mp hBbu])
    have hm' := hm _ hvf (fun e he => (hlocal.chord_le hD hmesh hmesh₁ hperiod' hreg hder e).trans
      (max_le (hch e he) hBh))
    have hsmall : u⁻¹ ≤ h₀ := by
      have hval : h₀⁻¹ ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hmin
      simpa using inv_anti₀ (inv_pos.mpr hh₀) hval
    have hperiod'' : 100000 * ((2 * D + 2) + 5) / u⁻¹ < J.side := by
      simpa only [add_assoc, show (2 : ℝ) + 5 = 7 by norm_num] using hperiod'
    have hc : flat ∈ chart rules.t.τ := (hflatMargin flat (by simpa only [dist_self] using hδ)).1
    have hc' : profileSample ψ D u p A O flat ∈ chart rules.t.τ :=
      (hm' _ (by simpa only [dist_self] using hδ)).1
    have hE := henergy J.H J.β J.R J.hs J.chain J.valid J.i hJ u⁻¹ hmesh hsmall hperiod''
      p A O (u⁻¹ • faceSite (0, 0)) hnear flat (profileSample ψ D u p A O flat) hc hc' hlocal
    change J.energy (profileSample ψ D u p A O flat) - J.energy flat ≤ _ at hE
    exact ⟨hm', by linarith only [hE, hcap]⟩
  have hp' : p ∈ faces := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htest.trans hFP⟩
  have hflat' (x : Site J.side J.side) (hx : x ∈ testSquare D s p) : flat x = flat p :=
    Subtype.ext ((hflat x (htest hx)).trans (hflat p hp).symm)
  have hl := hchain J.side (zero_lt_one.trans_le (hs₀.trans hs)) hS hFP hp' A O flat hflat hout
    hflat' (hflat p hp) hbase hδs hflatMargin hlow hfc hdata
  refine hl.weaken le_rfl ?_ (fun _ _ _ h => h)
  exact fun x hx => ⟨fun y hy => (hoff y hy).trans (hx.1 y hy), hx.2⟩

end SigmaModel.DelSampleJoin

