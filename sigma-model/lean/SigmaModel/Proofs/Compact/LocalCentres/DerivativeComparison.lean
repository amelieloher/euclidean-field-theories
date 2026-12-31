module

public import SigmaModel.Proofs.Compact.LocalCentres.Radial
public import SigmaModel.Proofs.Compact.LocalCentres.Taylor
public import SigmaModel.Proofs.Loc.Score.GoodCharts

/-!
# Difference of first jets at alignment (P2:L1084–1087)

Uniform second site derivatives allow one-site finite differences of
two close centre functions to be compared.
-/

public section

open SigmaModel.Compact Set

namespace SigmaModel.CompactLocalCentres

private theorem oneSite_segment {R n : ℕ} [NeZero R]
    (e : Sph n) (Y : Site R R) (v : Amb n) (hv : ‖v‖ ≤ 1)
    {τ t : ℝ} (_hτ : 0 < τ) (ht : 0 < t) (htτ : t ≤ τ / 16) (ht₁ : t ≤ 1 / 4)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    let w : Site R R → Amb n := fun y =>
      (e : Amb n) + s • (t • (Pi.single Y v : Site R R → Amb n) y)
    w ∈ ambientChart (chart (4 * τ)) ∧ ∀ y, (1 / 2 : ℝ) ≤ ‖w y‖ := by
  dsimp only
  let w (y : Site R R) := (e : Amb n) + s • (t • (Pi.single Y v : Site R R → Amb n) y)
  have hn := e.property
  rw [Metric.mem_sphere, dist_zero_right] at hn
  have hdist (y : Site R R) : ‖w y - (e : Amb n)‖ ≤ t := by
    dsimp [w]
    rw [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.1,
      Real.norm_of_nonneg ht.le]
    have h' : ‖(Pi.single Y v : Site R R → Amb n) y‖ ≤ 1 := by
      by_cases h : y = Y
      · subst y; simpa using hv
      · simp [h]
    have h'' := mul_le_mul_of_nonneg_left h' ht.le
    calc
      _ ≤ s * (t * 1) := mul_le_mul_of_nonneg_left h'' hs.1
      _ = s * t := by ring
      _ ≤ t := by have hh := mul_le_mul_of_nonneg_right hs.2 ht.le; simpa using hh
  have hhalf (y : Site R R) : (1 / 2 : ℝ) ≤ ‖w y‖ := by
    have h := norm_sub_norm_le (e : Amb n) (w y)
    rw [hn, norm_sub_rev] at h
    linarith [hdist y]
  have hnz (y : Site R R) : w y ≠ 0 := norm_ne_zero_iff.mp (by linarith [hhalf y])
  refine ⟨⟨hnz, ?_⟩, hhalf⟩
  intro b
  change ‖hat (w b.1) - hat (w b.tip)‖ < 4 * τ
  have hnear (y : Site R R) : ‖hat (w y) - (e : Amb n)‖ ≤ 2 * t :=
    LocScore.normalize_near_spin _ e (hdist y) (by linarith [hhalf y])
  have h := norm_sub_le_norm_sub_add_norm_sub (hat (w b.1)) (e : Amb n) (hat (w b.tip))
  rw [norm_sub_rev (e : Amb n)] at h
  linarith [hnear b.1, hnear b.tip]

theorem firstJet_diff_at_constant {R n : ℕ} [NeZero R]
    (F G : Config (Site R R) n → Amb n) {τ C t : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C) (ht : 0 < t) (htτ : t ≤ τ / 16) (ht₁ : t ≤ 1 / 4)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart (8 * τ))))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart (chart (8 * τ))))
    (hF₂ : ∀ q ∈ chart (8 * τ), ∀ (I : Fin 2 → Site R R) (v : Fin 2 → Amb n),
      (∀ j, ‖v j‖ ≤ 1) → ‖jet F q I v‖ ≤ C)
    (hG₂ : ∀ q ∈ chart (8 * τ), ∀ (I : Fin 2 → Site R R) (v : Fin 2 → Amb n),
      (∀ j, ‖v j‖ ≤ 1) → ‖jet G q I v‖ ≤ C)
    (hclose : ∀ q ∈ chart (4 * τ), ‖F q - G q‖ ≤ t ^ 2)
    (e : Sph n) (Y : Site R R) (v : Amb n) (hv : ‖v‖ ≤ 1) :
    ‖jet F (fun _ => e) ![Y] ![v] - jet G (fun _ => e) ![Y] ![v]‖ ≤
      (8 * C + 2) * t := by
  let a : Site R R → Amb n := fun _ => (e : Amb n)
  let z : Site R R → Amb n := t • Pi.single Y v
  let U : Set (Site R R → Amb n) := ambientChart (chart (8 * τ))
  have ho : IsOpen U := isOpen_ambientChart _ (isOpen_chart _)
  have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      a + s • z ∈ ambientChart (chart (4 * τ)) ∧
        ∀ y, (1 / 2 : ℝ) ≤ ‖(a + s • z) y‖ :=
    oneSite_segment e Y v hv hτ ht htτ ht₁ s hs
  have hseg' : ∀ s ∈ Icc (0 : ℝ) 1, a + s • z ∈ U := by
    intro s hs
    obtain ⟨hnz, hchart⟩ := (hseg s hs).1
    exact ⟨hnz, fun b => (hchart b).trans (by linarith)⟩
  have hTaylor (W : Config (Site R R) n → Amb n)
      (hW : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension W) U)
      (hW₂ : ∀ q ∈ chart (8 * τ), ∀ (I : Fin 2 → Site R R) (v : Fin 2 → Amb n),
        (∀ j, ‖v j‖ ≤ 1) → ‖jet W q I v‖ ≤ C) :
      ‖normalizedExtension W (a + z) -
        (normalizedExtension W a + t • jet W (fun _ => e) ![Y] ![v])‖ ≤
        4 * C * t ^ 2 := by
    have hB (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        ‖iteratedFDeriv ℝ 2 (normalizedExtension W) (a + s • z) (fun _ => z)‖ ≤
          4 * C * t ^ 2 := by
      have hh := weighted_jet_off_sphere W (chart (8 * τ)) (isOpen_chart _) hW
        (a + s • z) (hseg' s hs) (hseg s hs).2
        C hC (fun _ => 1) (fun _ => by norm_num)
        (fun q hq I v hv => by simpa using hW₂ q hq I v hv)
        ![Y,Y] ![v,v] (by intro i; fin_cases i <;> exact hv)
      have hz : (fun _ : Fin 2 => z) = fun i : Fin 2 => t • Pi.single (![Y,Y] i) (![v,v] i) := by
        funext i
        fin_cases i <;> rfl
      rw [hz, ContinuousMultilinearMap.map_smul_univ, norm_smul,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (by simpa using hh) (by positivity : 0 ≤ t ^ 2)).trans_eq
        (by ring)
    have hh := affineLine_taylor_bound (normalizedExtension W) U ho
      (hW.of_le (by simp)) a z hseg' (4 * C * t ^ 2) hB
    unfold jet
    simpa [iteratedFDeriv_one_apply, z, a] using hh
  have h₁ := hTaylor F hF hF₂
  have h₂ := hTaylor G hG hG₂
  have hnear (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖normalizedExtension F (a + s • z) - normalizedExtension G (a + s • z)‖ ≤ t ^ 2 := by
    obtain ⟨hnz, hq⟩ := (hseg s hs).1
    rw [normalizedExtension, normalizedExtension, dite_eq_left hnz, dite_eq_left hnz]
    exact hclose _ hq
  have hc₀ := hnear 0 (by norm_num)
  have hc₁ := hnear 1 (by norm_num)
  simp only [zero_smul, add_zero] at hc₀
  simp only [one_smul] at hc₁
  let d := jet F (fun _ => e) ![Y] ![v] - jet G (fun _ => e) ![Y] ![v]
  have he : t • d =
      (normalizedExtension F (a + z) - normalizedExtension G (a + z)) -
        (normalizedExtension F a - normalizedExtension G a) -
        (normalizedExtension F (a + z) -
          (normalizedExtension F a + t • jet F (fun _ => e) ![Y] ![v])) +
        (normalizedExtension G (a + z) -
          (normalizedExtension G a + t • jet G (fun _ => e) ![Y] ![v])) := by
    unfold d
    module
  have hbound : ‖t • d‖ ≤ (8 * C + 2) * t ^ 2 := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have hsub := norm_sub_le
      ((normalizedExtension F (a + z) - normalizedExtension G (a + z)) -
        (normalizedExtension F a - normalizedExtension G a))
      (normalizedExtension F (a + z) -
        (normalizedExtension F a + t • jet F (fun _ => e) ![Y] ![v]))
    have hsub' := norm_sub_le (normalizedExtension F (a + z) - normalizedExtension G (a + z))
      (normalizedExtension F a - normalizedExtension G a)
    linarith
  rw [norm_smul, Real.norm_of_nonneg ht.le] at hbound
  change ‖d‖ ≤ _
  apply (mul_le_mul_iff_right₀ ht).mp
  nlinarith

end SigmaModel.CompactLocalCentres




