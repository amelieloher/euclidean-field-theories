module

public import SigmaModel.Proofs.Stiff.DiskExtension.Potential
public import SigmaModel.Proofs.Stiff.DiskExtension.Majorant
public import SigmaModel.Proofs.Stiff.DiskExtension.Geometry
public import SigmaModel.Proofs.Stiff.DiskExtension.Inputs
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-!
# u.clk.centre-disk-extension

`CentreDiskExtension.proof : CentreDiskExtension.Stmt`, P2:L2789–2796: the smooth extension of
the conditional endpoint, without its singular site terms, has a positive Gaussian lower bound
and a finite weighted second moment of its Hessian, uniformly in the frame at the centres.
-/

public section

namespace SigmaModel

namespace CentreDiskExtension

open Compact Stiff Finset
open scoped RealInnerProductSpace

/-- The site radius of the disk domain is at most `2σ`. -/
theorem diskRadius_le_two_mul {σ : ℝ} (hσ : 0 ≤ σ) : diskRadius σ ≤ 2 * σ := by
  unfold diskRadius
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (σ ^ 2)]

/-- Where the truncation is the identity, the extension is the base potential. -/
theorem centreExtension_eq_base {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) {z : EuclidCoords g.X d} (hτ : 0 < D.tests.τ)
    (hz : ∀ x, ‖euclidSite z x‖ ≤ D.tests.τ / 32) :
    centreExtension D V E z = diskBase D V E (Function.Embedding.refl g.X) z := by
  classical
  have h (x : g.X) : cutCoord D.trunc D.tests.τ (euclidSite z x) = euclidSite z x :=
    cut_eq_self D.trunc hτ (hz x)
  have h0 : (∑ x : g.X, if x ∈ Set.range (Function.Embedding.refl g.X) then (0 : ℝ)
      else ‖euclidSite z x‖ ^ 2 / 2) = 0 :=
    sum_eq_zero fun x _ => ite_eq_left ⟨x, rfl⟩
  simp only [centreExtension, diskBase, h, Function.Embedding.refl_apply] at h0 ⊢
  rw [add_sub_cancel_right]
  convert (add_zero _).symm using 2

/-- The cost of one block is the square of the chord to the normalised mean. -/
theorem Wzero_eq_blockCost {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (q : Config g.X n)
    (V : Config g.Y n)
    (h : ∀ Y, meanL g φ Y (fun x => (q x : Amb n)) ≠ 0) :
    g.Wzero φ q V = blockCost g φ (fun Y => (V Y : Amb n)) (fun x => (q x : Amb n)) := by
  unfold Grid.Wzero blockCost
  refine sum_congr rfl fun Y _ => ?_
  have he : g.mean φ q Y = meanL g φ Y (fun x => (q x : Amb n)) := by
    rw [meanL_apply]
    rfl
  have hV : ‖(V Y : Amb n)‖ = 1 := norm_eq_of_mem_sphere (V Y)
  have h1 : ‖meanL g φ Y (fun x => (q x : Amb n))‖ ≠ 0 := norm_ne_zero_iff.mpr (h Y)
  rw [Grid.noiseChord, he, cost_eq, hat, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    norm_inv, norm_norm, inv_mul_cancel₀ h1, hV]
  ring

/-- The extension as the truncated energy of the spins at the centres. -/
theorem centreExtension_eq_pot {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (Dat : Data g (d+1) d)
    (hS : ∀ x, Dat.T.S x = (D.centres V x : Amb (d+1))) (he : ∀ x a, Dat.T.e x a = E x a)
    (hφ : Dat.φ = D.φ) (hK : Dat.K = D.incoming.K)
    (hV : Dat.V = fun Y => (V Y : Amb (d+1)))
    (hrem : Dat.rem = normalizedExtension (remainder D.incoming.K D.incoming.U))
    (hlz : Dat.lz = historyLog D V) (hb : Dat.b = D.b)
    {C Km K0 R1 Ch : ℝ} {Γ ξ : g.X → g.X → ℝ}
    (H : Dat.Bounds D.tests.τ C Km K0 R1 Ch Γ ξ) (z : EuclidCoords g.X d) :
    centreExtension D V E z = pot Dat D.trunc D.tests.τ (siteL g.X d z) := by
  obtain ⟨u, hu⟩ : ∃ u, u = cutSites D.trunc D.tests.τ (siteL g.X d z) := ⟨_, rfl⟩
  have hub : u ∈ Data.box (g := g) (d := d) D.tests.τ := hu ▸ cutSites_mem_box H.τ_pos _
  obtain ⟨q, _, hqe⟩ := Data.exists_config H hub
  have huz (x : g.X) : cutCoord D.trunc D.tests.τ (euclidSite z x) = u x := by
    rw [hu, cutSites, siteL_apply]
  have hspin : (fun x => spinAt (D.centres V x : Amb (d+1)) (E x)
      (cutCoord D.trunc D.tests.τ (euclidSite z x))) = fun x => (q x : Amb (d+1)) := by
    rw [hqe]
    funext x
    rw [huz, spinAt, CentreFrame.spin, hS, he, root_eq]
  have hmean (Y : g.Y) : meanL g D.φ Y (fun x => (q x : Amb (d+1))) ≠ 0 := by
    rw [hqe, ← hφ]
    exact Data.mean_ne_zero H hub Y
  have hZ : historyLog D V (fun x => (q x : Amb (d+1))) = Real.log (D.Z (q, V)) := by
    have h : (Sum.elim (fun x => (q x : Amb (d+1))) fun Y => (V Y : Amb (d+1))) =
        fun i => (joinState (q, V) i : Amb (d+1)) := by
      funext i
      rcases i with x | Y <;> rfl
    have h1 := CompactMinimumComparison.normalizedExtension_coe (D.Z ∘ splitState)
      (joinState (q, V))
    rw [historyLog, h, h1]
    rfl
  have hR : normalizedExtension (remainder D.incoming.K D.incoming.U)
      (fun x => (q x : Amb (d+1))) = D.incoming.U q - spinQuadratic D.incoming.K q :=
    CompactMinimumComparison.normalizedExtension_coe _ _
  have hquad (w : g.X → Amb d) :
      (∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (E x (w x)) (E y (w y))) / 2 =
        quadForm (g.A D.φ D.incoming.K) (Dat.frameL w) := by
    rw [quadForm]
    simp only [Data.frameL_apply, he]
  have hF : Dat.F u = D.incoming.U q + g.Wzero D.φ q V - Real.log (D.Z (q, V)) / D.b -
      quadForm (g.A D.φ D.incoming.K) (Dat.frameL u) +
      (∑ x, Real.log (1 - ‖u x‖ ^ 2)) / (2 * D.b) := by
    have h := Dat.F_eq u
    rw [← hqe, hrem, hlz, hb, hφ, hK, hV, hR, hZ, ← Wzero_eq_blockCost D.φ q V hmean] at h
    have hQ : quadForm D.incoming.K (fun x => (q x : Amb (d+1))) =
        spinQuadratic D.incoming.K q := (rfl)
    have hA : (∑ x, areaLog (u x)) = ∑ x, Real.log (1 - ‖u x‖ ^ 2) :=
      sum_congr rfl fun x _ => areaLog_eq _
    rw [hQ, hA] at h
    rw [h]
    ring
  have hG := CompactMinimumComparison.normalizedExtension_coe
    (fun q' => D.incoming.U q' + g.Wzero D.φ q' V - Real.log (D.Z (q', V)) / D.b) q
  have hsite : siteL g.X d z = fun x => euclidSite z x := funext fun x => siteL_apply z x
  have key : centreExtension D V E z =
      D.incoming.U q + g.Wzero D.φ q V - Real.log (D.Z (q, V)) / D.b +
        D.quad E (euclidSite z) - D.quad E u +
        (∑ x, Real.log (1 - ‖u x‖ ^ 2)) / (2 * D.b) := by
    unfold centreExtension
    simp only [huz] at hspin ⊢
    rw [hspin, hG]
  rw [key]
  unfold pot ConditionalData.quad
  rw [← hu, hφ, hK, hsite, hquad, hquad, hF]
  ring

/-- The estimates of the energy at the centres of admissible data. -/
theorem exists_data {g : Grid} {d : ℕ} (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (hE : Stiff.IsFrame (fun x => (D.centres V x : Amb (d+1))) E)
    {C DR ρ csp B Ch ch vh S0 S2 : ℝ} (hg : g.Legal) (hL : 10 ≤ g.L) (hφ : IsBump D.φ)
    (hτ0 : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1) (hC : 0 < C)
    (hτC : (2 * C + 1) * D.tests.τ ≤ 1 / 10) (hB : 0 < B) (hDR : 0 < DR)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hcsp : 8 ≤ g.L * csp)
    (hvh : 0 < vh) (hch : 0 < ch) (hCh : 0 < Ch) (hb : max 1 (Real.log Ch / ch) ≤ D.b)
    (hbτ : (D.tests.τ ^ 2)⁻¹ ≤ D.b) (hV : V ∈ chart (4 * D.tests.τ))
    (hAP : g.A D.φ D.incoming.K * g.P D.φ D.incoming.K = (g.Q D.φ).transpose)
    (hKsym : D.incoming.K.transpose = D.incoming.K)
    (hKrow : ∀ x, ∑ y, D.incoming.K x y = 0)
    (hKdec : ∀ x y, |D.incoming.K x y| ≤ B * Real.exp (-2 * csp * siteDist x y))
    (hhist : D.HistoryControl Ch ch vh)
    (hnear : ∀ x, ‖(D.centres V x : Amb (d+1)) - V (g.index x)‖ ≤ C * D.tests.τ)
    (hpred : ∀ x, ‖(D.centres V x : Amb (d+1)) - g.predict D.φ D.incoming.K V x‖ ≤
      C * D.tests.τ ^ 2)
    (hstp : ∀ x μ, ‖(D.centres V (x + SigmaModel.step g.fine g.fine μ) : Amb (d+1)) -
      D.centres V x‖ ≤ D.tests.τ / 4)
    (hrem : ∀ q : Config g.X (d+1), q ∈ chart D.tests.τ →
      ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (remainder D.incoming.K D.incoming.U))
        (fun x => (q x : Amb (d+1))) ∧
      (∀ x v, ‖v‖ ≤ 1 → |fderiv ℝ (normalizedExtension
        (remainder D.incoming.K D.incoming.U)) (fun x => (q x : Amb (d+1)))
          (Pi.single x v)| ≤ DR * D.tests.τ ^ 2) ∧
      (∀ x y v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |hess (normalizedExtension
        (remainder D.incoming.K D.incoming.U)) (fun x => (q x : Amb (d+1)))
          (Pi.single x v) (Pi.single y w)| ≤
            D.tests.τ * (DR * Real.exp (-(csp / 2) * siteDist x y))))
    (hsum0 : ∀ x : g.X, ∑ y, Real.exp (-(ρ / g.L) * siteDist x y) ≤ S0)
    (hsum2 : ∀ x : g.X, ∑ y, (siteDist x y : ℝ) ^ 2 *
      Real.exp (-(ρ / g.L) * siteDist x y) ≤ S2) :
    ∃ Dat : Data g (d+1) d,
      (∀ x, Dat.T.S x = (D.centres V x : Amb (d+1))) ∧ (∀ x a, Dat.T.e x a = E x a) ∧
      Dat.φ = D.φ ∧ Dat.K = D.incoming.K ∧ Dat.V = (fun Y => (V Y : Amb (d+1))) ∧
      Dat.rem = normalizedExtension (remainder D.incoming.K D.incoming.U) ∧
      Dat.lz = historyLog D V ∧ Dat.b = D.b ∧
      Dat.Bounds D.tests.τ C (B * (S0 + S2)) (B * S0) DR 1
        (fun x y => DR * Real.exp (-(2 * ρ / g.L) * siteDist x y))
        (fun x y => Real.exp (-vh * siteDist (g.index x) (g.index y))) := by
  choose e he using fun x => (hE x).2.1
  let T : CentreFrame g.X (d+1) d :=
    { S := fun x => (D.centres V x : Amb (d+1))
      e := fun x => (e x).toContinuousLinearMap
      unit := fun x => (hE x).1
      norm_e := fun x a => (e x).norm_map a
      orth := fun x a => by
        have h := (hE x).2.2 a
        rwa [he x] at h }
  refine ⟨
    { T := T
      φ := D.φ
      K := D.incoming.K
      V := fun Y => (V Y : Amb (d+1))
      p := g.predict D.φ D.incoming.K V
      rem := normalizedExtension (remainder D.incoming.K D.incoming.U)
      lz := historyLog D V
      b := D.b }, fun _ => rfl, fun x a => by rw [he x]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hL0 : 0 < g.L := lt_of_lt_of_le (by norm_num) hL
  have hLr : (0 : ℝ) < g.L := by exact_mod_cast hL0
  have h8 : 4 / (g.L : ℝ) ≤ csp / 2 := by
    rw [div_le_iff₀ hLr]
    linarith
  have h2ρ : 2 * ρ / g.L ≤ 2 / g.L := div_le_div_of_nonneg_right (by linarith) hLr.le
  have h24 : 2 / (g.L : ℝ) ≤ 4 / g.L := div_le_div_of_nonneg_right (by norm_num) hLr.le
  have hrate : 2 * ρ / g.L ≤ csp / 2 := h2ρ.trans (h24.trans h8)
  have h4 : 0 ≤ 4 / (g.L : ℝ) := div_nonneg (by norm_num) hLr.le
  have hEle (x y : g.X) (r : ℝ) (hr : 2 * ρ / g.L ≤ r) :
      Real.exp (-r * siteDist x y) ≤ Real.exp (-(2 * ρ / g.L) * siteDist x y) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _))
  have hρ1r : ρ / g.L ≤ 2 * ρ / g.L := div_le_div_of_nonneg_right (by linarith) hLr.le
  have hKρ (x y : g.X) : |D.incoming.K x y| ≤ B * Real.exp (-(ρ / g.L) * siteDist x y) := by
    refine (hKdec x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    have h1 : ρ / g.L ≤ 2 * csp := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (siteDist x y))
    linarith
  have hrow (x : g.X) := row_mass_moment (D.incoming.K x) (fun y => (siteDist x y : ℝ)) hB.le
    (fun _ => Nat.cast_nonneg _) (hKρ x) (hsum0 x) (hsum2 x)
  have hb1 : 1 ≤ D.b := (le_max_left _ _).trans hb
  have hCe : Ch * Real.exp (-ch * D.b) ≤ 1 := history_small hCh hch hb
  have hhis (q : Config g.X (d+1)) (hq : q ∈ chart D.tests.τ) :=
    history_bounds D hhist hvh.le V hV q hq
  refine
    { τ_pos := hτ0
      τ_le := hτ1
      C_pos := hC
      small := hτC
      b_pos := zero_lt_one.trans_le hb1
      b_le := ?_
      near := hnear
      pred := hpred
      step := hstp
      V_unit := fun Y => norm_eq_of_mem_sphere (V Y)
      Q_nonneg := fun Y x => CompactGridFacts.Q_nonneg hφ g Y x
      Q_sum := fun Y => CompactGridFacts.Q_sum hφ hg hL Y
      K_symm := fun x y => congrFun (congrFun hKsym y) x
      K_row := hKrow
      K_mass := fun x => (hrow x).1
      K_moment := fun x => (hrow x).2
      equation := fun x => prediction_equation g D.φ D.incoming.K hAP V x
      rem_smooth := fun q hq => (hrem q hq).1
      lz_smooth := fun q hq => (hhis q hq).1
      rem_one := fun q hq x v hv => (hrem q hq).2.1 x v hv
      rem_two := fun q hq x y v w hv hw => ?_
      lz_one := fun q hq x v hv => ((hhis q hq).2.1 x v hv).trans hCe
      lz_two := fun q hq x y v w hv hw => ?_ }
  · have h := inv_anti₀ (inv_pos.mpr (pow_pos hτ0 2)) hbτ
    rw [inv_inv] at h
    exact (one_div D.b).trans_le h
  · refine ((hrem q hq).2.2 x y v w hv hw).trans (mul_le_mul_of_nonneg_left ?_ hτ0.le)
    exact mul_le_mul_of_nonneg_left (hEle x y (csp / 2) hrate) hDR.le
  · refine ((hhis q hq).2.2 x y v w hv hw).trans ?_
    exact mul_le_mul_of_nonneg_right hCe (Real.exp_nonneg _)

end CentreDiskExtension

open CentreDiskExtension Compact Stiff Finset in
/-- **u.clk.centre-disk-extension** (P2:L2789–2796). -/
theorem CentreDiskExtension.proof : CentreDiskExtension.Stmt := by
  intro d hd c B a vh hc hB ha hvh trunc
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (vh / 4) := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = min (c / 2) (min a ρ) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := hρ ▸ min_le_left _ _
  have hρv : ρ ≤ vh / 4 := hρ ▸ min_le_right _ _
  have hcs0 : 0 < cs := hcs ▸ lt_min (half_pos hc) (lt_min ha hρ0)
  have hcsc : cs ≤ c / 2 := hcs ▸ min_le_left _ _
  have hcsa : cs ≤ a := hcs ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcsρ : cs ≤ ρ := hcs ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cs, B + 1, hcs0, by positivity, fun csp hcsp => ?_⟩
  obtain ⟨L₀, hL₀, hgeo⟩ := centre_geometry (d+1) (by omega) a B ha hB
  refine ⟨L₀, hL₀, fun L hL hLcsp M M' p Cc ac hM hM' _ hCc hac => ?_⟩
  obtain ⟨C, τg, hC, hτg, hgeom⟩ := hgeo Cc ac hCc hac
  obtain ⟨DR, τR, hDR, hτR, hremb⟩ := remainder_bounds (d+1) (by omega) B csp M M' hB hcsp hM hM'
  obtain ⟨Mc, hMc, hcutb⟩ := cut_derivative_bounds (d := d) trunc
  have hL10 : 10 ≤ L := hL₀.trans hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hrate : 0 < ρ / L := div_pos hρ0 hLr
  obtain ⟨S0, hS0, hsum0⟩ := CompactMinimumComparison.graph_exp_mass hrate
  obtain ⟨S2, hS2, hsum2⟩ := torus_sq_exp_mass hrate
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ,
      Kc = majorantConst B C (B * (S0 + S2)) DR vh := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1 : ℝ, G1 = Data.gradConst C (B * S0) DR 1 + Kc * S0 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = Mc ^ 2 * Kc + G1 * Mc := ⟨_, rfl⟩
  have hKm0 : 0 < B * (S0 + S2) := mul_pos hB (add_pos hS0 hS2)
  have hKc0 : 0 < Kc := by
    rw [hKc]
    unfold majorantConst
    positivity
  have hG0 : 0 ≤ G1 := by
    have h : 0 ≤ Data.gradConst C (B * S0) DR 1 := by
      unfold Data.gradConst
      positivity
    rw [hG1]
    exact add_nonneg h (mul_pos hKc0 hS0).le
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact add_nonneg (mul_nonneg (sq_nonneg _) hKc0.le) (mul_nonneg hG0 hMc.le)
  obtain ⟨τ₀, hτ₀0, hτ₀1, hτ₀C, hτ₀g, hτ₀R, hτ₀S2, hτ₀S0⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧
      τ₀ ≤ 1 / (10 * (2 * C + 1)) ∧ τ₀ ≤ τg ∧ τ₀ ≤ τR ∧ τ₀ ≤ 1 / (Z * S2 + 1) ∧
      τ₀ ≤ c / (2 * (L : ℝ) ^ 2 * (Z * S0 + 1)) := by
    have h1 : 0 < 1 / (10 * (2 * C + 1)) := by positivity
    have h2 : 0 < 1 / (Z * S2 + 1) := by
      have := mul_nonneg hZ0 hS2.le
      positivity
    have h3 : 0 < c / (2 * (L : ℝ) ^ 2 * (Z * S0 + 1)) := by
      have := mul_nonneg hZ0 hS0.le
      positivity
    refine ⟨min 1 (min (1 / (10 * (2 * C + 1))) (min τg (min τR (min (1 / (Z * S2 + 1))
      (c / (2 * (L : ℝ) ^ 2 * (Z * S0 + 1))))))),
      lt_min one_pos (lt_min h1 (lt_min hτg (lt_min hτR (lt_min h2 h3)))), ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨τ₀, 1 / 128, hτ₀0, by norm_num, by norm_num, ?_⟩
  intro tests _ hrad j Ader Ch ch hCh hch
  refine ⟨max 1 (Real.log Ch / ch), le_max_left _ _, ?_⟩
  intro g hgL D hDt hDtr hb hin V hV E hE
  obtain ⟨hg, hφ, _, hprec, hquad, hstep, hbτ, ⟨Sstar, hcent⟩, hhist⟩ := hin
  subst tests trunc L
  obtain ⟨hτ, hττ, hσ, hστ, _, _⟩ := hrad
  have hτ1 : D.tests.τ ≤ 1 := hττ.trans hτ₀1
  have hτC : (2 * C + 1) * D.tests.τ ≤ 1 / 10 := by
    have h := hττ.trans hτ₀C
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hV2 (e : Bond g.coarse) : chord V e ≤ 2 * D.tests.τ := (hV e).le
  have hV4 : V ∈ chart (4 * D.tests.τ) := fun e => (hV e).trans_le (by linarith)
  obtain ⟨_, hAlow, hAmom, hAP, hPsum, hPred⟩ := hprec
  obtain ⟨hKsym, hKrow, _, hKdec⟩ := hquad
  have hcentre (x : g.X) : ‖(D.centres V x : Amb (d+1)) - g.T D.φ D.incoming.K V x‖ ≤
      Cc * (D.tests.τ ^ 2 * g.majorant ac V x + g.majorant ac V x ^ 2) :=
    (hcent.2.2.2.2 V hV4 x).2.2
  obtain ⟨hnear, hpred, hstp⟩ := hgeom g hg hL D.φ D.incoming.K hPsum hPred D.tests.τ hτ
    (hττ.trans hτ₀g) V hV2 (fun x => (D.centres V x : Amb (d+1))) hcentre
  have hR : 3 ≤ g.fine :=
    hg.1.trans (le_trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le two_pos hg.2.1)) hg.2.2.1)
  have hrem := hremb g.fine hR D.tests.τ hτ (hττ.trans hτ₀R) hτ1 D.b p D.incoming.U
    D.incoming.K hstep hKdec
  obtain ⟨Dat, hS, he, hDφ, hDK, hDV, hDrem, hDlz, hDb, H⟩ :=
    exists_data D V E hE hg hL10 hφ hτ hτ1 hC hτC hB hDR hρ0 hρ1 hLcsp hvh hch hCh hb hbτ hV4
      hAP hKsym hKrow hKdec hhist hnear hpred hstp hrem (hsum0 g.fine) (hsum2 g.fine)
  have hρg : 2 * (ρ / g.L) = 2 * ρ / g.L := (mul_div_assoc _ _ _).symm
  have hKe (x y : g.X) : |Dat.K x y| ≤ B * Real.exp (-(2 * ρ / g.L) * siteDist x y) := by
    rw [hDK]
    refine (hKdec x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    have h1 : 2 * ρ / g.L ≤ 2 * csp := by
      rw [div_le_iff₀ hLr]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (siteDist x y))
    linarith
  have hrange : RangeData Dat D.trunc D.tests.τ C (B * (S0 + S2)) (B * S0) DR 1
      (fun x y => DR * Real.exp (-(2 * ρ / g.L) * siteDist x y))
      (fun x y => Real.exp (-vh * siteDist (g.index x) (g.index y))) c B a cs
      (fun x y => Real.exp (-(2 * ρ / g.L) * siteDist x y)) Mc Kc S0 S2 Z :=
    { bounds := H
      Mc_pos := hMc
      cut := fun w a' b ha' hb' => hcutb _ hτ w a' b ha' hb'
      E_nonneg := fun _ _ => Real.exp_nonneg _
      E_symm := fun x y => by rw [siteDist_symm_eq]
      E_diag := fun x => by rw [siteDist_self_eq, Nat.cast_zero, mul_zero, Real.exp_zero]
      ker := fun x y => by
        rw [hKc]
        exact kernel_le Dat hg hC.le hKm0.le hDR.le hρ0.le hρ1 hρv hKe x y
      Kc_nonneg := hKc0.le
      row := fun x => by
        refine (sum_le_sum fun y _ => Real.exp_le_exp.mpr ?_).trans (hsum0 g.fine x)
        refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (Nat.cast_nonneg _)
        linarith
      G_nonneg := hG1 ▸ hG0
      Z_ge := by rw [hZ, hG1]
      cstar_pos := hcs0
      cstar_c := hcsc
      cstar_a := hcsa
      coer := by
        rw [hDφ, hDK]
        exact hAlow
      moment := by
        rw [hDφ, hDK]
        exact hAmom
      weight := fun x => by
        refine le_trans (sum_le_sum fun y _ => ?_) (hsum2 g.fine x)
        exact weighted_exp_le hLr hcsρ (Nat.cast_nonneg _)
      small_low := by
        have h := hττ.trans hτ₀S0
        have h0 := mul_nonneg hZ0 hS0.le
        rw [le_div_iff₀ (by positivity)] at h
        rw [le_div_iff₀ (by positivity)]
        have h1 : 0 ≤ D.tests.τ * (2 * (g.L : ℝ) ^ 2) := by positivity
        linarith
      small_range := by
        have h := hττ.trans hτ₀S2
        have h0 := mul_nonneg hZ0 hS2.le
        rw [le_div_iff₀ (by positivity)] at h
        linarith
      L_pos := lt_of_lt_of_le (by norm_num) hL10 }
  have hW : centreExtension D V E = fun z => pot Dat D.trunc D.tests.τ (siteL g.X d z) :=
    funext fun z => centreExtension_eq_pot D V E Dat hS he hDφ hDK hDV hDrem hDlz hDb H z
  obtain ⟨h1, h2⟩ := potential_bounds hrange hW
  refine ⟨h1, h2, fun z hz => ?_⟩
  refine centreExtension_eq_base D V E hτ fun x => ?_
  have h := (hz x).le.trans (diskRadius_le_two_mul hσ.le)
  linarith

end SigmaModel
