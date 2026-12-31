module

public import SigmaModel.Proofs.Compact.LocalCentres.MajorantTail
public import SigmaModel.Proofs.Compact.LocalCentres.DerivativeBound
public import SigmaModel.Proofs.Compact.LocalCentres.WeightedComposition

/-!
# Refined centre error (P2:L1084–1093)

The first jet error at alignment is small, and the weighted second jets
bound the quadratic remainder on the folded ambient segment.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic Set

namespace SigmaModel.CompactLocalCentres

private theorem tangentProjection_norm_le {n : ℕ} (e : Sph n) (v : Amb n) :
    ‖tangentProjection e v‖ ≤ 2 * ‖v‖ := by
  rw [tangentProjection_apply]
  have hn := e.property
  rw [Metric.mem_sphere, dist_zero_right] at hn
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
  have h := abs_real_inner_le_norm (e : Amb n) v
  rw [hn, one_mul] at h
  linarith

private theorem prediction_direction {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (K : Matrix g.X g.X ℝ) (hrow : ∀ x, ∑ Y, g.P φ K x Y = 1)
    (x : g.X) (e : Sph n) (h : g.Y → Amb n) :
    fderiv ℝ (normalizedExtension (fun V => g.T φ K V x)) (fun _ => (e : Amb n)) h =
      ∑ Y, g.P φ K x Y • tangentProjection e (h Y) := by
  have he : h = ∑ Y, Pi.single Y (h Y) := by
    ext Y
    simp [Finset.sum_apply, Finset.sum_pi_single]
  conv_lhs => rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro Y _
  have hj := T_constant_jet g φ K hrow x e Y (h Y)
  simpa [jet, iteratedFDeriv_one_apply] using hj

private theorem one_site_decay {R : ℕ} {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (o Y : Site R R) :
    C * Real.exp (-ρ * diameter (Fin.cons o ![Y])) ≤ C * Real.exp (-ρ * siteDist o Y) := by
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Real.exp_le_exp]
  have hd : (siteDist o Y : ℝ) ≤ diameter (Fin.cons o ![Y]) := by
    exact_mod_cast siteDist_le_diameter (Fin.cons o ![Y]) 0 1
  nlinarith

/-- The uniform refined error estimate for a fixed set of scalar bounds. -/
@[expose] def CentreMajorantEstimate (n : ℕ) (a ρ cstar r C Cstar Dloc B : ℝ) : Prop :=
  ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (_hrow : ∀ x, ∑ Y, g.P φ K x Y = 1),
    (∀ x Y, |g.P φ K x Y| ≤ Cstar * Real.exp (-cstar * siteDist (g.index x) Y)) →
    ∀ (τ t : ℝ), 0 < τ → 0 < t → t ≤ τ / 16 → t ≤ 1 / 4 → t ≤ τ ^ 4 →
    ∀ (x : g.X) (S Sstar : Config g.Y n → Sph n),
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => (S V : Amb n)))
      (ambientChart (chart (8 * τ))) →
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => (Sstar V : Amb n)))
      (ambientChart (chart (8 * τ))) →
    (∀ V ∈ chart (8 * τ), ∀ m : ℕ, 1 ≤ m → m ≤ 2 → ∀ (I : Fin m → g.Y)
      (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
      ‖jet (fun V => (S V : Amb n)) V I v‖ ≤ C * Real.exp (-ρ * diameter
        (Fin.cons (g.index x) I)) ∧
      ‖jet (fun V => (Sstar V : Amb n)) V I v‖ ≤ C * Real.exp (-ρ * diameter
        (Fin.cons (g.index x) I))) →
    (∀ V ∈ chart (4 * τ), ‖(S V : Amb n) - Sstar V‖ ≤ t ^ 2) →
    (∀ e : Sph n, S (fun _ => e) = e) →
    (∀ e Y v, jet (fun V => (Sstar V : Amb n)) (fun _ => e) ![Y] ![v] =
      jet (fun V => g.T φ K V x) (fun _ => e) ![Y] ![v]) →
    (∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ l : ℕ, Dloc ≤ (l : ℝ) →
      (∀ Y, siteDist (g.index x) Y ≤ l → V Y = V' Y) →
      ‖(S V : Amb n) - S V'‖ ≤ Dloc * Real.exp (-r * l)) →
    (∀ V ∈ chart (4 * τ), ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ ≤ 1 / 4) →
    ∀ V ∈ chart (4 * τ), ‖(S V : Amb n) - g.T φ K V x‖ ≤
      B * (τ ^ 2 * g.majorant a V x + g.majorant a V x ^ 2)

/-- Quantitative centre estimate from the local jet bounds and agreement
estimates, for a fixed strength and a fixed incoming energy. -/
theorem refined_centre_uniform (hfold : CompactFoldContract.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (a ρ cstar r C Cstar Dloc : ℝ)
    (ha : 0 < a) (hρ : 2 * a < ρ) (hcstar : 2 * a < cstar)
    (hr : 2 * a < r) (hC : 0 < C) (hCstar : 0 < Cstar) (hDloc : 0 ≤ Dloc) :
    ∃ B : ℝ, 0 < B ∧ CentreMajorantEstimate n a ρ cstar r C Cstar Dloc B := by
  obtain ⟨Cs, hCs, hsum⟩ := sum_weighted_chord ha.le (show a < ρ / 2 by linarith)
  obtain ⟨Cp, hCp, hpred⟩ := sum_weighted_chord ha.le (show a < cstar by linarith)
  obtain ⟨Cq, hCq, hsq⟩ := weighted_chord_square_sum ha.le hcstar
  obtain ⟨Cf, hCf, htail⟩ := folded_value_error ha.le hr hDloc
  obtain ⟨Ct, hCt, htaylor⟩ := normalizedPrediction_taylor n
  let B := 1 + (8 * C + 2) * Cs + 4 * C * Cs ^ 2 + Cf +
    16 * Cstar * Cq + Ct * (Cstar * Cp) ^ 2
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro g φ K hrow hP τ t hτ ht htt ht₁ ht₂ x S Sstar hs hsstar hjets hclose hconst
    hder hloc hpredsmall V hV
  let e := V (g.index x)
  let p := g.majorant a V x
  have hp : 0 ≤ p := majorant_nonneg g a V x
  obtain ⟨W, hW, hcap, hWdist, hWchanged⟩ := foldedField_data hfold hn V x hV
  let u : g.Y → Amb n := fun Y => (W Y : Amb n) - e
  let a₀ : g.Y → Amb n := fun _ => (e : Amb n)
  let FS := normalizedExtension (fun V => (S V : Amb n))
  let FT := normalizedExtension (fun V : Config g.Y n => g.T φ K V x)
  have hnormsum : (∑ Y, Real.exp (-(ρ / 2) * siteDist (g.index x) Y) * ‖u Y‖) ≤ Cs * p := by
    refine (Finset.sum_le_sum (fun Y _ => mul_le_mul_of_nonneg_left
      (hWdist Y) (Real.exp_nonneg _))).trans (hsum g n V x)
  have hF₂ (q : Config g.Y n) (hq : q ∈ chart (8 * τ)) (I : Fin 2 → g.Y)
      (v : Fin 2 → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) :
      ‖jet (fun V => (S V : Amb n)) q I v‖ ≤
        C * ∏ i, Real.exp (-(ρ / 2) * siteDist (g.index x) (I i)) := by
    refine ((hjets q hq 2 (by norm_num) (by norm_num) I v hv).1).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
    have hh : ∑ i, (siteDist (g.index x) (I i) : ℝ) ≤
      2 * (diameter (Fin.cons (g.index x) I) : ℝ) := by
      exact_mod_cast sum_dist_le_card_diameter (g.index x) I
    nlinarith
  have hseg (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) :
      a₀ + s • u ∈ ambientChart (chart (8 * τ)) ∧
        ∀ Y, (1 / 2 : ℝ) ≤ ‖(a₀ + s • u) Y‖ :=
    ambient_cap_segment e W hτ hW hcap s hs'
  have hessian (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ 2 FS (a₀ + s • u) (fun _ => u)‖ ≤ 4 * C * Cs ^ 2 * p ^ 2 := by
    have hh := weighted_multilinear_eval (iteratedFDeriv ℝ 2 FS (a₀ + s • u))
      (4 * C) (fun Y => Real.exp (-(ρ / 2) * siteDist (g.index x) Y))
      (fun I v hv => by
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
          weighted_jet_off_sphere (fun V => (S V : Amb n))
          (chart (8 * τ)) (isOpen_chart _) hs (a₀ + s • u)
          (hseg s hs').1 (hseg s hs').2 C hC.le
          (fun Y => Real.exp (-(ρ / 2) * siteDist (g.index x) Y))
          (fun _ => by positivity) hF₂ I v hv)
      (fun _ => u)
    refine hh.trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h := pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => by positivity) hnormsum 2
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * C)).trans_eq (by ring)
  have hTaylor := affineLine_taylor_bound FS (ambientChart (chart (8 * τ)))
    (isOpen_ambientChart _ (isOpen_chart _)) (hs.of_le (by simp)) a₀ u
    (fun s hs' => (hseg s hs').1) _ hessian
  have hWread : a₀ + u = fun Y => (W Y : Amb n) := by
    funext Y
    change (e : Amb n) + ((W Y : Amb n) - e) = _
    abel
  change ‖FS (a₀ + u) - (FS a₀ + fderiv ℝ FS a₀ u)‖ ≤ _ at hTaylor
  rw [hWread, show FS (fun Y => (W Y : Amb n)) = S W from normalizedExtension_coe _ W,
    show FS a₀ = S (fun _ => e) from normalizedExtension_coe _ _, hconst] at hTaylor
  have hdjet (Y : g.Y) (v : Amb n) (hv : ‖v‖ ≤ 1) :
      ‖jet (fun V => (S V : Amb n)) (fun _ => e) ![Y] ![v] -
        jet (fun V => g.T φ K V x) (fun _ => e) ![Y] ![v]‖ ≤
        (8 * C + 2) * τ ^ 2 * Real.exp (-(ρ / 2) * siteDist (g.index x) Y) := by
    rw [← hder e Y v]
    have ha₀ : (fun _ : g.Y => e) ∈ chart (8 * τ) := fun b => by simpa [chord] using hτ
    exact first_jet_exp_small _ _ hτ hC.le (by linarith) ht htt ht₁ ht₂ hs hsstar
      (fun q hq I v hv => ((hjets q hq 2 (by norm_num) (by norm_num) I v hv).1).trans
        (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith))))
      (fun q hq I v hv => ((hjets q hq 2 (by norm_num) (by norm_num) I v hv).2).trans
        (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith))))
      hclose (g.index x) e
      (fun Y v hv => (hjets _ ha₀ 1 (by norm_num) (by norm_num) ![Y] ![v]
          (fun i => by fin_cases i; exact hv)).1.trans (one_site_decay hC.le (by linarith) _ _))
      (fun Y v hv => (hjets _ ha₀ 1 (by norm_num) (by norm_num) ![Y] ![v]
          (fun i => by fin_cases i; exact hv)).2.trans (one_site_decay hC.le (by linarith) _ _))
      Y v hv
  have hd : ‖fderiv ℝ FS a₀ u - fderiv ℝ FT a₀ u‖ ≤ (8 * C + 2) * Cs * τ ^ 2 * p := by
    have hh := linear_weighted_eval (fderiv ℝ FS a₀ - fderiv ℝ FT a₀)
      ((8 * C + 2) * τ ^ 2) (fun Y => Real.exp (-(ρ / 2) * siteDist (g.index x) Y))
      (fun Y v hv => by simpa [jet, iteratedFDeriv_one_apply, FS, FT, a₀] using hdjet Y v hv) u
    change ‖fderiv ℝ FS a₀ u - fderiv ℝ FT a₀ u‖ ≤ _ at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hnormsum (by positivity)).trans_eq (by ring))
  have hfold := htail g n x S V W hWchanged (fun l hl => hloc V hV W hW l hl)
  have hprednorm : ‖g.predict φ K V x - (e : Amb n)‖ ≤ Cstar * Cp * p := by
    have he : g.predict φ K V x - (e : Amb n) =
        ∑ Y, g.P φ K x Y • ((V Y : Amb n) - e) := by
      unfold Grid.predict
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow x, one_smul]
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_smul, Real.norm_eq_abs]
    refine (Finset.sum_le_sum (fun Y _ => mul_le_mul_of_nonneg_right (hP x Y)
      (norm_nonneg _))).trans ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hpred g n V x) hCstar.le).trans_eq (by ring)
  have hPT := htaylor g φ K hrow x e V (hpredsmall V hV)
  have hTP : ‖g.T φ K V x - ((e : Amb n) +
      ∑ Y, g.P φ K x Y • tangentProjection e ((V Y : Amb n) - e))‖ ≤
        Ct * (Cstar * Cp) ^ 2 * p ^ 2 := by
    exact hPT.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hprednorm 2) hCt.le).trans_eq (by ring))
  have hlin : ‖fderiv ℝ FT a₀ u -
      ∑ Y, g.P φ K x Y • tangentProjection e ((V Y : Amb n) - e)‖ ≤
      16 * Cstar * Cq * p ^ 2 := by
    rw [prediction_direction g φ K hrow x e u, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub, ← map_sub]
    have hsub (Y : g.Y) : u Y - ((V Y : Amb n) - e) = (W Y : Amb n) - V Y := by
      unfold u; abel
    simp_rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    have hWsq (Y : g.Y) : ‖(W Y : Amb n) - V Y‖ ≤ 8 * ‖(V Y : Amb n) - e‖ ^ 2 := by
      by_cases he : W Y = V Y
      · simp [he]
      · have h := hWchanged Y he
        have hn (q : Sph n) : ‖(q : Amb n)‖ = 1 := by
          have hq := q.property
          rwa [Metric.mem_sphere, dist_zero_right] at hq
        have hh := norm_sub_le (W Y : Amb n) (V Y : Amb n)
        rw [hn, hn] at hh
        nlinarith
    calc
      _ ≤ ∑ Y, 16 * Cstar * (Real.exp (-cstar * siteDist (g.index x) Y) *
          ‖(V Y : Amb n) - e‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro Y _
        rw [norm_smul, Real.norm_eq_abs]
        have hproj := (tangentProjection_norm_le e ((W Y : Amb n) - V Y)).trans
          (mul_le_mul_of_nonneg_left (hWsq Y) (by norm_num))
        have h := mul_le_mul (hP x Y) hproj (norm_nonneg _) (by positivity)
        exact h.trans_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hsq g n V x) (by positivity)).trans_eq (by ring)
  have htotal := norm_sub_le_norm_sub_add_norm_sub (S V : Amb n) (S W : Amb n)
    (g.T φ K V x)
  have htotal' := norm_sub_le_norm_sub_add_norm_sub (S W : Amb n)
    ((e : Amb n) + fderiv ℝ FS a₀ u) (g.T φ K V x)
  have htotal'' := norm_sub_le_norm_sub_add_norm_sub
    ((e : Amb n) + fderiv ℝ FS a₀ u)
    ((e : Amb n) + fderiv ℝ FT a₀ u) (g.T φ K V x)
  have htotal''' := norm_sub_le_norm_sub_add_norm_sub
    ((e : Amb n) + fderiv ℝ FT a₀ u)
    ((e : Amb n) + ∑ Y, g.P φ K x Y • tangentProjection e ((V Y : Amb n) - e))
    (g.T φ K V x)
  rw [add_sub_add_left_eq_sub] at htotal''
  rw [add_sub_add_left_eq_sub] at htotal'''
  rw [norm_sub_rev ((e : Amb n) + ∑ Y, g.P φ K x Y •
    tangentProjection e ((V Y : Amb n) - e))] at htotal'''
  have hb : ‖(S V : Amb n) - g.T φ K V x‖ ≤
      (8 * C + 2) * Cs * τ ^ 2 * p +
        (4 * C * Cs ^ 2 + Cf + 16 * Cstar * Cq + Ct * (Cstar * Cp) ^ 2) * p ^ 2 := by
    nlinarith only [htotal, htotal', htotal'', htotal''', hfold, hTaylor, hd, hlin, hTP]
  refine hb.trans ?_
  dsimp [B]
  have h₁ : 0 ≤ (4 * C * Cs ^ 2 + Cf + 16 * Cstar * Cq + Ct * (Cstar * Cp) ^ 2) := by positivity
  nlinarith only [mul_nonneg h₁ (mul_nonneg (sq_nonneg τ) hp),
    mul_nonneg (show 0 ≤ (8 * C + 2) * Cs by positivity) (sq_nonneg p),
    mul_nonneg (sq_nonneg τ) hp, sq_nonneg p]

end SigmaModel.CompactLocalCentres


