module

public import SigmaModel.Proofs.Point.Tests.Scale
public import SigmaModel.Proofs.Point.Tests.Estimates
public import SigmaModel.Statements.Excess.Rectangle
public import SigmaModel.Statements.Mass.Angles
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Mob.TrialGradient.Scales

/-! RangeTests, l.range.tests, L7360–L7383. The pressure window admits every
period in the requested range. The grid reserve and the literal chord
supply a common pair of smooth, centred, normalised tests. -/

public section

open MeasureTheory

namespace SigmaModel.RangeTests

open FormCalc

private theorem grid_data {n L j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H β b : ℝ}
    (hH : 2 ≤ H) (hβ : H ≤ β) (hj : j ≤ gridTop n L H β)
    (hb : IsRemaining n β ((L : ℝ)^j) b) :
    ∃ B : ℕ → ℝ, MassGridData n L H β B j ∧ B j = b := by
  classical
  have hbase : (2 * Real.pi)⁻¹ ≤ H :=
    (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])).trans (by linarith)
  have hex (i : ℕ) : ∃ B : ℝ, i ≤ gridTop n L H β → IsRemaining n β ((L : ℝ)^i) B := by
    by_cases hi : i ≤ gridTop n L H β
    · obtain ⟨B, hB, _⟩ := GridRemaining.proof n hn L hL H β hbase hβ i hi
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose B hB using hex
  exact ⟨B, ⟨hβ, hj, hB⟩, isRemaining_unique hn (hB j hj) hb⟩

private theorem direction_smooth {n L j : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    {H β : ℝ} {B : ℕ → ℝ} (hgrid : MassGridData n L H β B j)
    {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) {s : ℝ} (hs : 0 < s)
    (hb : 2 ≤ B j) (hbs : (6 * s + 1)^3 ≤ B j) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mobDirection (n := n) (L := L) ρ s B j) := by
  apply (MobDirectionSmooth.proof n L hL ρ hρ s hs B j ?_).1
  intro i hi
  have hanti := SpinPredictionBounds.remaining_anti hn hL
    (hgrid.2.2 i (hi.trans hgrid.2.1)) (hgrid.2.2 j hgrid.2.1) hi
  exact ⟨by linarith, MobTrialGradientProof.smoothing_threshold hs (hbs.trans hanti)⟩

private theorem pressure_window_side {n L R : ℕ} {H a K β p : ℝ} (hR : 3 ≤ R)
    (ha : a * rBeta n β ≤ R) (hp : IsPressure n β p)
    (hw : ∀ (t w : ℕ) [NeZero t] [NeZero w], (R : ℝ)/4 ≤ t → t ≤ 2 * R →
      (R : ℝ)/4 ≤ w → w ≤ 2 * R → 0 ≤ excess n β p t w ∧ excess n β p t w ≤ K) :
    MassAdmittedSide n L 1 H a K β R :=
  ⟨hR, ha, Or.inr ⟨p, hp, fun t w _ _ _ _ => hw t w⟩⟩

private theorem dyadic_ge (N : ℕ) : ∃ L : ℕ, N ≤ L ∧ IsDyadic L := by
  refine ⟨2^N, ?_, ⟨N, rfl⟩⟩
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    have h : 0 < (2 : ℕ)^N := by positivity
    omega

private theorem energy_rescale {β ξ ε : ℝ} {L ℓ : ℕ} (hβ : 0 < β)
    (hξ : 0 < ξ) (hε : 0 < ε) (hL : 0 < L) (hℓ : 0 < ℓ)
    (h : ε * ξ / L < ℓ) :
    2 * β / (ℓ : ℝ)^2 ≤ (2 * ((L : ℝ)/ε)^2) * β / ξ^2 := by
  have hl : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have he : ξ ≤ ((L : ℝ)/ε) * ℓ := by
    have h' := (div_lt_iff₀ hL').1 h
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hε).2 (by nlinarith only [h'])
  have hs := pow_le_pow_left₀ hξ.le he 2
  rw [mul_pow] at hs
  apply (div_le_div_iff₀ (by positivity : 0 < (ℓ : ℝ)^2)
    (by positivity : 0 < ξ^2)).2
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*β by positivity)]

theorem proof_of (hangles : MassAngles.Stmt) (hwindow : CountWindow.Stmt) :
    RangeTests.Stmt := by
  intro n hn a ha
  obtain ⟨ρ, hρ⟩ := MobNormalizer.proof.1
  obtain ⟨L₀, hL₀, hA⟩ := hangles n hn ρ hρ
  obtain ⟨L, hL, hdyadic⟩ := dyadic_ge L₀
  have hL2 : 2 ≤ L := hL₀.trans hL
  let : NeZero L := ⟨by omega⟩
  obtain ⟨H, hH, hA⟩ := hA L hL hdyadic
  obtain ⟨s, hs, hA⟩ := hA H le_rfl
  obtain ⟨K, bW, hK, hbW, hW⟩ := hwindow n hn a ha
  obtain ⟨D, η, h, hD, hη, hh, hA⟩ := hA 1 le_rfl a K ha hK.le
  obtain ⟨bA, _, hA⟩ := hA h le_rfl
  let Bstar := max H (max bA (max 2 ((6*s+1)^3)))
  obtain ⟨C₀, ε, bS, hC₀, hε, hbS, hS⟩ :=
    RangeTestScale.proof n L hn hL2 H a Bstar hH ha (le_max_left _ _) h hh
  let k : ℝ := (1 + 2 * D)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have hkD : k * (2 * D) ≤ 1 := by
    dsimp [k]
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity : 0 < 1 + 2 * D)).2
    linarith
  let c := min (ε / L) (k^2 * η)
  let C := 1 + 5 * (L : ℝ)^h * ε + 2 * ((L : ℝ)/ε)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C₀, c, C, max bS bW, hC₀, hc, hC,
    hbW.trans_le (le_max_right _ _), ?_⟩
  intro β z hβ hz hz'
  let ξ := (rBeta n β ^ (-2 : ℤ) + z / β).sqrt⁻¹
  have hβS := (le_max_left bS bW).trans hβ
  have hβH := hbS.trans hβS
  have hβpos : 0 < β := by linarith
  obtain ⟨j, b, hj, hb, hb', hjlo, hjhi, hshift, hsize⟩ := hS β z hβS hz hz'
  obtain ⟨B, hgrid, hBj⟩ := grid_data hn hL2 hH hβH (by omega) hb
  have hBstar : Bstar ≤ B j := hBj ▸ hb'
  have hba : bA ≤ B j := (le_max_left bA _).trans
    ((le_max_right H _).trans hBstar)
  have hB2 : 2 ≤ B j := (le_max_left 2 _).trans
    ((le_max_right bA _).trans ((le_max_right H _).trans hBstar))
  have hBs : (6*s+1)^3 ≤ B j := (le_max_right 2 _).trans
    ((le_max_right bA _).trans ((le_max_right H _).trans hBstar))
  let l := L^j
  let m := L^h
  have hl : 0 < l := by dsimp [l]; positivity
  have hLpos : 0 < L := by omega
  rw [← Nat.cast_pow] at hjlo hjhi
  change ε * ξ / L < (l : ℝ) at hjlo
  change (l : ℝ) ≤ ε * ξ at hjhi
  change β / ξ^2 ≤ _ at hshift
  have hm : 1 ≤ m := by dsimp [m]; exact one_le_pow₀ (by omega)
  have hξ : 0 < ξ := by
    have hp : 0 < ε * ξ := (by positivity : 0 < (l : ℝ)).trans_le hjhi
    exact (mul_pos_iff_of_pos_left hε).1 hp
  let y := mobDirection (n := n) (L := L) ρ s B j
  have hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y :=
    direction_smooth hn hL2 hgrid hρ hs hB2 hBs
  let α := Real.sqrt (B j / h)
  let v := massAngleLong (R := 0) l m
  let o := massAngleAcross (R := 0) l
  let F := angleLocal y hy α k 0 (0 : Site 0 0) v
  let G := angleLocal y hy α k 0 o v
  have hF : F.sites = massAngleSupport 0 v l := angleLocal_sites y hy α k 0 0 v
  have hG : G.sites = massAngleSupport o v l := angleLocal_sites y hy α k 0 o v
  obtain ⟨hneF, hneG, hsep, hdiam, hdist⟩ := common_geometry (m := m) hl hm
  refine ⟨F, G, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hF]
  · rwa [hG]
  · rw [hF, hG]
    intro x hx x' hx'
    have hsep' : (l : ℝ) ≤ siteDist x x' := by exact_mod_cast hsep x hx x' hx'
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hξ.le).trans ?_
    have hle : ε / L * ξ ≤ (l : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact hjlo.le
    exact hle.trans hsep'
  · rw [hF, hG]
    intro x hx x' hx'
    have hd : (siteDist x x' : ℝ) ≤ 5 * ((m : ℝ) * l) := by
      exact_mod_cast hdiam x hx x' hx'
    have hℓ : (l : ℝ) ≤ ε * ξ := hjhi
    calc
      _ ≤ 5 * ((m : ℝ) * l) := hd
      _ ≤ (5 * (L : ℝ)^h * ε) * ξ := by
        simp only [m, Nat.cast_pow]
        nlinarith only [mul_le_mul_of_nonneg_left hℓ
          (show 0 ≤ 5 * (L : ℝ)^h by positivity)]
      _ ≤ C * ξ := mul_le_mul_of_nonneg_right (by
        dsimp [C]
        linarith [sq_nonneg ((L : ℝ)/ε)]) hξ.le
  intro R _ hR haR
  have hsizeR : 40 * (m*l) ≤ R := by
    have hsize' := hsize.trans haR
    rw [pow_add, mul_comm ((L : ℝ)^j)] at hsize'
    exact_mod_cast hsize'
  refine ⟨?_, ?_⟩
  · rw [hF, hG]
    exact hdist R hsizeR
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  obtain ⟨p, hp⟩ := LocPressureExists.proof n hn β hβpos
  have hside := pressure_window_side (L := L) (H := H) hR haR hp
    (hW β p ((le_max_right bS bW).trans hβ) hp R haR).2
  obtain ⟨hN, hpair⟩ := hA β B j R hgrid hba hside 0
  let vR := massAngleLong (R := R) l m
  let oR := massAngleAcross (R := R) l
  let FR := centredLocal y hy α k μ 0 vR
  let GR := centredLocal y hy α k μ oR vR
  have hN' : MassAngleNorms β D l h 0 vR
      (massAngleCentred μ y α 0 vR) (massAngleCentred μ y α (0 + oR) vR) := hN
  obtain ⟨him, hinv, hFn, hGn, hEn⟩ :=
    normalised_bounds y hy α k hh hl hβpos hD hk.le hkD 0 vR hN' hn
  simp only [zero_add] at him hinv hFn hGn hEn
  refine ⟨FR, GR, ?_, ?_, ?_, ?_, him, hinv, hFn, hGn, ?_, ?_⟩
  · rw [hF]
    change (centredLocal y hy α k μ 0 vR).sites ⊆ _
    rw [centredLocal_sites]
    change massAngleSupport 0 (massAngleLong l m) l ⊆ _
    rw [← project_long (R := R) l m, ← project_zero (R := R), image_support]
  · rw [hG]
    change (centredLocal y hy α k μ oR vR).sites ⊆ _
    rw [centredLocal_sites]
    change massAngleSupport (massAngleAcross l) (massAngleLong l m) l ⊆ _
    rw [← project_long (R := R) l m, ← project_across (R := R) l, image_support]
  · intro q
    have h := centredLocal_project y hy α k μ (0 : Site 0 0) v q
    simp only [project_zero, v, project_long] at h
    exact h
  · intro q
    have h := centredLocal_project y hy α k μ o v q
    simp only [o, v, project_across, project_long] at h
    exact h
  · change (∫ q, ∑ x, (‖FR.grad q x‖^2 + ‖GR.grad q x‖^2) ∂μ) ≤ C * β / ξ^2
    refine hEn.trans ((energy_rescale hβpos hξ hε hLpos hl hjlo).trans ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hβpos.le
    dsimp [C]
    linarith [show 0 ≤ 5 * (L : ℝ)^h * ε by positivity]
  · intro w hw hw'
    have hw'' : w ≤ β / ((L : ℝ) ^ (2*h) * ((L : ℝ)^j)^2) := by
      refine hw'.trans (hshift.trans_eq ?_)
      congr 1
      rw [Nat.mul_add, pow_add, mul_comm 2 j, pow_mul, mul_comm]
    have hp := hpair w hw hw''
    change η ≤ (massPairing μ w
      (funCls μ (fun q => (massAngleCentred μ y α (0 + oR) vR (ambient q) : ℂ)))
      (funCls μ (fun q => (massAngleCentred μ y α 0 vR (ambient q) : ℂ)))).re at hp
    rw [zero_add] at hp
    change c ≤ (massPairing μ w (funCls μ GR.val) (funCls μ FR.val)).re
    dsimp only [GR, FR]
    rw [centredLocal_class, centredLocal_class, pairing_scale]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hp (by positivity))

end SigmaModel.RangeTests


