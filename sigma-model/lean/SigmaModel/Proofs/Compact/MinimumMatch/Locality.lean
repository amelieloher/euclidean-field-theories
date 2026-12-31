module

public import SigmaModel.Statements.Compact.Centres
public import SigmaModel.Proofs.Compact.MinimumMatch.LocalResidual
public import SigmaModel.Proofs.Compact.MinimumMatch.ResidualMass
public import SigmaModel.Proofs.Compact.Covariance.Covariance
public import SigmaModel.Proofs.Compact.Force.Proof

/-!
# CompactMinimumLocality, P2:L1055–1074 (identical-location comparison).
-/

public section

namespace SigmaModel

open Compact CompactMinimumComparison

namespace CompactMinimumComparison

/-- Extract the tangent-coordinate description of the two minimum spins and
compare through a copied inner patch. -/
private theorem locality_large_chart {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (I : Incoming g n)
    {b τ C rate a ε G k H B : ℝ} (hb : 1 ≤ b) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hC : 0 ≤ C) (ha : 0 < a) (hε : 0 < ε) (hG : 0 < G)
    (hk : 0 < k) (hkε : 2 * k ≤ ε / 4) (hkr : k ≤ rate / 4)
    (hH : 1 ≤ H) (hB : 0 < B)
    (hU : IsRegularEnergy τ C rate I.U)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (V V' : Config g.Y n) (hV : V ∈ chart (8 * τ)) (hV' : V' ∈ chart (8 * τ))
    (T T' : Config g.X n) (hT : ∀ x, (T x : Amb n) = g.T φ I.K V x)
    (hT' : ∀ x, (T' x : Amb n) = g.T φ I.K V' x)
    (u : TangentCoords T) (u' : TangentCoords T')
    (hu : ∀ y, ‖u y‖ ≤ τ / 1024) (hu' : ∀ y, ‖u' y‖ ≤ τ / 1024)
    (hmin : ∀ w : TangentCoords T, (∀ y, ‖w y‖ ≤ τ / 32) →
      g.W φ b I.U V u ≤ g.W φ b I.U V w)
    (hmin' : ∀ w : TangentCoords T', (∀ y, ‖w y‖ ≤ τ / 32) →
      g.W φ b I.U V' u' ≤ g.W φ b I.U V' w)
    (hc : ChartControl g φ I b τ a ε G V T) (hg : g.Legal)
    (x : g.X) (l : ℕ)
    (hagree : ∀ Y, siteDist (g.index x) Y ≤ l → V Y = V' Y)
    (hMass : ∑ y, Real.exp (-ε * siteDist (g.index x) (g.index y)) ≤ B)
    (ht : ∀ y, 2 * siteDist (g.index x) (g.index y) ≤ l →
      ‖(T y : Amb n) - T' y‖ ≤ (H * Real.exp (-k * l)) ^ 2)
    (hτlarge : 1024 * (H * Real.exp (-k * l)) ≤ τ) :
    ‖Bg.spinGraphChart (T x) (u x) - Bg.spinGraphChart (T' x) (u' x)‖ ≤
      (3 * Real.sqrt (B * ((3 * C * Real.exp rate + 4 + G) ^ 2 + G ^ 2)) / a) *
        (H * Real.exp (-k * l)) := by
  classical
  let h := H * Real.exp (-k * l)
  have hh : 0 < h := by dsimp [h]; positivity
  have hhτ : h ≤ τ / 1024 := by change 1024 * h ≤ τ at hτlarge; linarith
  have hh1 : h ≤ 1 := by linarith
  let P (y : g.X) := 2 * siteDist (g.index x) (g.index y) ≤ l
  let S' := graphConfig T' u' (fun y => by linarith [hu' y])
  let z : TangentCoords T := fun y =>
    if P y then SpinOutput.project (T y) (S' y) else 0
  have hzclose (y : g.X) (hy : P y) : ‖(S' y : Amb n) - T y‖ ≤ τ / 128 := by
    calc
      _ ≤ ‖(S' y : Amb n) - T' y‖ + ‖(T' y : Amb n) - T y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ‖u' y‖ + h ^ 2 := by
        rw [graphConfig_coe, norm_sub_rev (T' y : Amb n) (T y : Amb n)]
        exact add_le_add (graph_chord (T' y) (u' y) (by linarith [hu' y])) (ht y hy)
      _ ≤ _ := by
        have hh2 : h ^ 2 ≤ h := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
        linarith [hu' y]
  have hz (y : g.X) : ‖z y‖ ≤ τ / 128 := by
    by_cases hy : P y
    · simpa only [z, ite_eq_left hy] using (project_le_chord (T y) (S' y)).trans (hzclose y hy)
    · simpa [z, hy] using (show 0 ≤ τ / 128 by positivity)
  have hcopy (y : g.X) (hy : P y) :
      Bg.spinGraphChart (T y) (z y) = Bg.spinGraphChart (T' y) (u' y) := by
    have he := (copy_spin (T y) (S' y) (by linarith) (hzclose y hy)).2
    simpa only [z, ite_eq_left hy, S', graphConfig_coe] using he
  let K := 3 * C * Real.exp rate + 4
  have hK : 0 < K := by dsimp [K]; positivity
  let A := K + G
  let R (y : g.X) := if 4 * siteDist (g.index x) (g.index y) ≤ l then A * h else G
  have hR (y : g.X) (v : Bg.SpinTangent (T y)) (hv : ‖v‖ ≤ 1) :
      |fderiv ℝ (fun w : TangentCoords T => g.W φ b I.U V w) z (Pi.single y v)| ≤ R y := by
    by_cases hy : 4 * siteDist (g.index x) (g.index y) ≤ l
    · simp only [R, ite_eq_left hy]
      have hcopy' (j : g.X) (hj : siteDist j y ≤ l / 4 ∨ g.index j = g.index y) :
          Bg.spinGraphChart (T j) (z j) = Bg.spinGraphChart (T' j) (u' j) := by
        apply hcopy j
        rcases hj with hj | hj
        · have h₁ := index_dist_le g hg j y
          have h₂ := Bg.PathGeometry.dist_triangle (g.index x) (g.index y) (g.index j)
          rw [Bg.PathGeometry.dist_comm (g.index y) (g.index j)] at h₂
          exact (show 2 * siteDist (g.index x) (g.index j) ≤ l by omega)
        · change 2 * siteDist (g.index x) (g.index j) ≤ l
          rw [hj]
          omega
      have hδ := ht y (show 2 * siteDist (g.index x) (g.index y) ≤ l by omega)
      have hYe := hagree (g.index y) (by omega)
      have hinc (p : Bg.SpinTangent (T y)) (hp : ‖p‖ ≤ 1) :
          -(K * h ^ 2) ≤ g.W φ b I.U V (z + Pi.single y (h • p)) - g.W φ b I.U V z := by
        have hlow := local_increment_lower φ I hb hτ hτ1 hC hU hdom V V' hV hV' T T'
          hT hT' z u' hz hu' hmin' y (l / 4) hYe hcopy' hδ hh hhτ p hp
        have hflo : ((l / 4 : ℕ) : ℝ) ≥ (l : ℝ) / 4 - 1 := by
          have hh := Nat.div_add_mod l 4
          have hm := Nat.mod_lt l (by norm_num : 0 < 4)
          have h₁ : (l : ℝ) = 4 * ((l / 4 : ℕ) : ℝ) + (l % 4 : ℕ) := by exact_mod_cast hh.symm
          have h₂ : ((l % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hm
          linarith
        have hr0 : 0 < rate := by linarith
        have hex : Real.exp (-rate * (l / 4 : ℕ)) ≤ Real.exp rate * h := by
          calc
            _ ≤ Real.exp (rate + -k * l) := by
              rw [Real.exp_le_exp]
              nlinarith [mul_nonneg (sub_nonneg.mpr hkr) (show 0 ≤ (l : ℝ) by positivity)]
            _ ≤ _ := by
              rw [Real.exp_add]
              dsimp only [h]
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (Real.exp_nonneg _) hH) (by positivity)
        have hcost : C * Real.exp (-rate * (l / 4 : ℕ)) * (3 * h) + 4 * h ^ 2 / b ≤
            K * h ^ 2 := by
          have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex hC)
            (show 0 ≤ 3 * h by positivity)
          have h₂ : 4 * h ^ 2 / b ≤ 4 * h ^ 2 := div_le_self (by positivity) hb
          dsimp only [K]
          nlinarith
        linarith
      have hseg (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
          ∀ j, ‖(z + s • (h • (Pi.single y v : TangentCoords T))) j‖ ≤ τ / 32 := by
        intro j
        by_cases hj : j = y
        · subst hj
          change ‖z j + s • (h • (Pi.single j v : TangentCoords T) j)‖ ≤ _
          rw [Pi.single_eq_same]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh.le]
          have hsa : |s| ≤ 1 := abs_le.mpr hs
          have hsm := mul_le_mul hsa (mul_le_mul_of_nonneg_left hv hh.le)
            (show 0 ≤ h * ‖v‖ by positivity) zero_le_one
          linarith [hz j]
        · change ‖z j + s • (h • (Pi.single y v : TangentCoords T) j)‖ ≤ _
          rw [Pi.single_eq_of_ne hj, smul_zero, smul_zero, add_zero]
          linarith [hz j]
      have hplus := hinc v hv
      have hminus := hinc (-v) (by simpa using hv)
      rw [Pi.single_smul] at hplus
      have hm : z + Pi.single y (h • -v) = z - h • (Pi.single y v : TangentCoords T) := by
        simp [Pi.single_smul, Pi.single_neg, smul_neg, sub_eq_add_neg]
      rw [hm] at hminus
      have hbound := gradient_from_increments (fun w : TangentCoords T => g.W φ b I.U V w)
        z (Pi.single y v) hh hG.le (fun s hs => hc.smooth _ (hseg s hs))
        (fun s hs => hc.diagonal _ (hseg s hs) y v hv) hplus hminus
      calc
        _ ≤ K * h ^ 2 / h + G * h := hbound
        _ = A * h := by dsimp [A]; field_simp
    · simp only [R, ite_eq_right hy]
      exact hc.gradient z (fun j => by linarith [hz j]) y v hv
  have hres : ∑ y, (Real.exp (-ε * siteDist (g.index x) (g.index y)) * R y) ^ 2 ≤
      B * (A ^ 2 + G ^ 2) * h ^ 2 := by
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hR0 (y : g.X) : 0 ≤ R y := by dsimp only [R]; split <;> positivity
    refine residual_mass (fun y : g.X => Real.exp (-ε * siteDist (g.index x) (g.index y)))
      R (fun y => 4 * siteDist (g.index x) (g.index y) ≤ l) hA hG.le hh.le
      (fun y => ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (by positivity))⟩)
      hR0 hMass (fun y hy => by simp [R, hy]) ?_
    intro y hy
    refine ⟨by simp [R, hy], ?_⟩
    have hd : (l : ℝ) < 4 * (siteDist (g.index x) (g.index y) : ℝ) := by
      exact_mod_cast (Nat.lt_of_not_ge hy)
    calc
      _ ≤ Real.exp (-2 * k * l) := by rw [Real.exp_le_exp]; nlinarith
      _ = (Real.exp (-k * l)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := by
        dsimp only [h]
        gcongr
        exact le_mul_of_one_le_left (Real.exp_nonneg _) hH
  have hcompare := comparison_point_bound T ha hε (show 0 ≤ B * (A ^ 2 + G ^ 2) by positivity)
    hh.le u z (fun j => by linarith [hu j]) (fun j => by linarith [hz j]) hmin hc.smooth
    x (hc.weighted (g.index x)) R hR hres
  rw [← hcopy x (by simp [P, siteDist])]
  have hc' := graph_lipschitz (T x) (u x) (z x) (by linarith [hu x]) (by linarith [hz x])
  rw [norm_sub_rev (u x) (z x)] at hc'
  refine hc'.trans ((mul_le_mul_of_nonneg_left hcompare (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_)
  dsimp only [A, K, h]
  ring

end CompactMinimumComparison

/-- The identical-location version of P2:L1074. -/
theorem CompactMinimumLocality.proof :
    CompactMinimumLocality.Stmt := by
  intro n hn φ hφ cstar Cstar csp hcstar hCstar hcsp L hL C rate agr hC hrate hagr
  obtain ⟨a, ε, G, τ₀, ha, hε, hG, hτ₀, hτ₀1, hsetup⟩ :=
    comparison_setup CompactCovariance.proof CompactMinimumForce.proof n hn φ hφ
      cstar Cstar csp C rate hcstar hCstar hcsp hC hrate L hL
  obtain ⟨P, hP, hpred⟩ := prediction_locality hcstar hCstar
  obtain ⟨B, hB, hmass⟩ := fine_exp_mass hε L
  let k := min (cstar / 8) (min (ε / 8) (rate / 4))
  have hk : 0 < k := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hkp : 2 * k ≤ cstar / 4 := by
    have h : k ≤ cstar / 8 := min_le_left _ _
    linarith
  have hkε : 2 * k ≤ ε / 4 := by
    have h : k ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hkr : k ≤ rate / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let H := 3 * P + 1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  let A := 3 * C * Real.exp rate + 4 + G
  let D₀ := (5 + 3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a) * H
  let D := D₀ * Real.exp k
  have hD₀ : 0 < D₀ := by dsimp [D₀, H]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, k, τ₀, hD, hk, hτ₀, hτ₀1, ?_⟩
  intro τ hτ hτle s₀ b hb g I hg hLg hI hdom Sstar hSstar V hV V' hV' x lreal hDl hagreeReal
  let l := ⌊lreal⌋₊
  have hreal : 0 ≤ lreal := hD.le.trans hDl
  have hlf : (l : ℝ) ≤ lreal := Nat.floor_le hreal
  have hlf' : lreal < (l : ℝ) + 1 := Nat.lt_floor_add_one lreal
  have hagree (Y : g.Y) (hy : siteDist (g.index x) Y ≤ l) : V Y = V' Y :=
    hagreeReal Y ((by exact_mod_cast hy : (siteDist (g.index x) Y : ℝ) ≤ l).trans hlf)
  have hfinal : D₀ * Real.exp (-k * l) ≤ D * Real.exp (-k * lreal) := by
    dsimp only [D]
    rw [mul_assoc D₀, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD₀.le
    nlinarith
  refine le_trans ?_ hfinal
  have hτ1 : τ < 1 := hτle.trans_lt hτ₀1
  have hb1 : 1 ≤ b := by
    have h := inv_anti₀ (sq_pos_of_pos hτ) (pow_le_one₀ hτ.le hτ1.le : τ ^ 2 ≤ 1)
    exact (by simpa using h : (1 : ℝ) ≤ (τ ^ 2)⁻¹).trans hb
  have hV8 : V ∈ chart (8 * τ) := fun e => (hV e).trans (by linarith)
  have hV8' : V' ∈ chart (8 * τ) := fun e => (hV' e).trans (by linarith)
  obtain ⟨T, hT, u, hu, he, hmin⟩ := hSstar V hV8
  obtain ⟨T', hT', u', hu', he', hmin'⟩ := hSstar V' hV8'
  have hc := hsetup τ hτ hτle b hb g I hg hLg hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
    hdom V hV8 T hT
  have hc' := hsetup τ hτ hτle b hb g I hg hLg hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
    hdom V' hV8' T' hT'
  have hu₀ := hc.interior u hu hmin
  have hu₀' := hc'.interior u' hu' hmin'
  have ht (y : g.X) (hy : 2 * siteDist (g.index x) (g.index y) ≤ l) :
      ‖(T y : Amb n) - T' y‖ ≤ 3 * P * Real.exp (-(cstar / 4) * l) := by
    rw [hT y, hT' y]
    exact (hat_sub_bound _ _ ((hdom V hV8).1 y) ((hdom V' hV8').1 y)).trans
      (by have h := hpred g φ I.K hI.2.2.2.1 V V' (g.index x) l hagree y hy
          nlinarith)
  let h := H * Real.exp (-k * l)
  have hh : 0 < h := by dsimp [h, H]; positivity
  have htp (y : g.X) (hy : 2 * siteDist (g.index x) (g.index y) ≤ l) :
      ‖(T y : Amb n) - T' y‖ ≤ h ^ 2 := by
    calc
      _ ≤ 3 * P * Real.exp (-(cstar / 4) * l) := ht y hy
      _ ≤ H ^ 2 * Real.exp (-2 * k * l) := by
        apply mul_le_mul _ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        · dsimp [H]; nlinarith
        · nlinarith
      _ = _ := by dsimp only [h]; rw [mul_pow, ← Real.exp_nat_mul]; push_cast; congr 1; ring
  have htp' : ‖(T x : Amb n) - T' x‖ ≤ h := by
    calc
      _ ≤ 3 * P * Real.exp (-(cstar / 4) * l) := ht x (by simp [siteDist])
      _ ≤ _ := by
        dsimp only [h]
        apply mul_le_mul _ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        · dsimp [H]; linarith
        · nlinarith
  rw [he x, he' x]
  change ‖Bg.spinGraphChart (T x) (u x) - Bg.spinGraphChart (T' x) (u' x)‖ ≤ _
  by_cases hlarge : 1024 * h ≤ τ
  · have h := locality_large_chart φ I hb1 hτ hτ1 hC.le ha hε hG hk hkε hkr hH hB
      hI.1 hdom V V' hV8 hV8' T T' hT hT' u u' hu₀ hu₀' hmin hmin' hc hg x l
      hagree (hmass g hg hLg (g.index x)) htp hlarge
    refine h.trans ?_
    change (3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a) * (H * Real.exp (-k * l)) ≤ _
    change (3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a) * (H * Real.exp (-k * l)) ≤
      (5 + 3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a) * H * Real.exp (-k * l)
    rw [mul_assoc (5 + 3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
      (by positivity)
  · have hbound :
      ‖Bg.spinGraphChart (T x) (u x) - Bg.spinGraphChart (T' x) (u' x)‖ ≤
        2 * ‖u x‖ + h + 2 * ‖u' x‖ := by
      calc
        _ ≤ ‖Bg.spinGraphChart (T x) (u x) - T x‖ +
            ‖(T x : Amb n) - T' x‖ + ‖(T' x : Amb n) - Bg.spinGraphChart (T' x) (u' x)‖ := by
          exact (norm_sub_le_norm_sub_add_norm_sub _ (T' x : Amb n) _).trans
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (T x : Amb n) _) le_rfl)
        _ ≤ _ := add_le_add (add_le_add (graph_chord (T x) (u x) (by linarith [hu₀ x]))
            htp') (by rw [norm_sub_rev]; exact graph_chord (T' x) (u' x) (by linarith [hu₀' x]))
    refine hbound.trans (le_trans (show 2 * ‖u x‖ + h + 2 * ‖u' x‖ ≤ 5 * h by
      linarith [hu₀ x, hu₀' x, lt_of_not_ge hlarge]) ?_)
    change 5 * (H * Real.exp (-k * l)) ≤
      (5 + 3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a) * H * Real.exp (-k * l)
    rw [mul_assoc (5 + 3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity)

end SigmaModel


