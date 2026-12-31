module

public import SigmaModel.Proofs.Stiff.DiskExtension.Energy

/-!
# The fine-site derivative of the conditional energy (P2:L2842–2846)

Helpers for `CentreChangeDecay.Stmt`. The energy in the spins is the sum of the kinetic form,
the incoming remainder, the block observation cost and `-log Z / b`. Its derivative at one site
is bounded, and two such derivatives differ only through far kinetic entries, the remainder and
the history if the two spin fields agree near the site.
-/

public section

namespace SigmaModel.CentreChangeDecay

open Compact CentreDiskExtension Finset
open scoped RealInnerProductSpace

variable {g : Grid} {n d : ℕ}

/-- The conditional energy as a function of the fine spins. -/
@[expose] noncomputable def energy (D : Data g n d) (p : g.X → Amb n) : ℝ :=
  quadForm D.K p + D.rem p + blockCost g D.φ D.V p - D.lz p / D.b

variable {D D' : Data g n d} {τ C Km K0 R1 Ch : ℝ} {Γ ξ : g.X → g.X → ℝ}

private theorem diff_rem_lz (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d}
    (hu : u ∈ Data.box τ) :
    DifferentiableAt ℝ D.rem (D.T.spin u) ∧ DifferentiableAt ℝ D.lz (D.T.spin u) := by
  obtain ⟨q, hq, he⟩ := Data.exists_config H hu
  have h1 := H.rem_smooth q hq
  have h2 := H.lz_smooth q hq
  rw [he] at h1 h2
  exact ⟨h1.differentiableAt (by simp), h2.differentiableAt (by simp)⟩

private theorem diff_quad_block (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d}
    (hu : u ∈ Data.box τ) : DifferentiableAt ℝ (quadForm D.K) (D.T.spin u) ∧
      DifferentiableAt ℝ (blockCost g D.φ D.V) (D.T.spin u) :=
  ⟨(contDiff_quadForm D.K (m := 1)).contDiffAt.differentiableAt (by norm_num),
    (contDiffAt_blockCost g D.φ D.V (Data.mean_ne_zero H hu) (m := 1)).differentiableAt
      (by norm_num)⟩

theorem differentiableAt_energy (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d}
    (hu : u ∈ Data.box τ) : DifferentiableAt ℝ (energy D) (D.T.spin u) := by
  have h1 := diff_rem_lz H hu
  have h2 := diff_quad_block H hu
  exact ((h2.1.add h1.1).add h2.2).sub (h1.2.mul_const D.b⁻¹)

theorem fderiv_energy (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d}
    (hu : u ∈ Data.box τ) (x : g.X) (w : Amb n) :
    fderiv ℝ (energy D) (D.T.spin u) (Pi.single x w) =
      ⟪∑ y, D.K x y • D.T.spin u y, w⟫ +
        fderiv ℝ D.rem (D.T.spin u) (Pi.single x w) +
        g.Q D.φ (g.index x) x * fderiv ℝ (cost (D.V (g.index x)))
          (meanL g D.φ (g.index x) (D.T.spin u)) w -
        fderiv ℝ D.lz (D.T.spin u) (Pi.single x w) / D.b := by
  have h1 := diff_rem_lz H hu
  have h2 := diff_quad_block H hu
  have h := (((h2.1.hasFDerivAt.add h1.1.hasFDerivAt).add h2.2.hasFDerivAt).sub
    (h1.2.hasFDerivAt.mul_const D.b⁻¹))
  change HasFDerivAt (energy D) _ (D.T.spin u) at h
  rw [h.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_quadForm D.K H.K_symm,
    fderiv_blockCost g D.φ D.V (Data.mean_ne_zero H hu), inv_mul_eq_div]

/-- A linear functional bounded on the unit ball, read on a vector of length at most two. -/
theorem abs_clm_le_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E →L[ℝ] ℝ)
    {c : ℝ} (hf : ∀ v, ‖v‖ ≤ 1 → |f v| ≤ c) {w : E} (hw : ‖w‖ ≤ 2) : |f w| ≤ 2 * c := by
  have h : ‖(2 : ℝ)⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_ofNat]
    linarith
  have h1 := hf _ h
  rw [map_smul, smul_eq_mul, abs_mul, abs_inv, Nat.abs_ofNat] at h1
  linarith

private theorem abs_block_term (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d}
    (hu : u ∈ Data.box τ) (x : g.X) {w : Amb n} (hw : ‖w‖ ≤ 2) :
    |g.Q D.φ (g.index x) x * fderiv ℝ (cost (D.V (g.index x)))
      (meanL g D.φ (g.index x) (D.T.spin u)) w| ≤ 2 := by
  have hQ1 : g.Q D.φ (g.index x) x ≤ 1 := by
    rw [← H.Q_sum (g.index x)]
    exact single_le_sum (f := fun x' => g.Q D.φ (g.index x) x')
      (fun z _ => H.Q_nonneg _ z) (mem_univ x)
  have h : |fderiv ℝ (cost (D.V (g.index x))) (meanL g D.φ (g.index x) (D.T.spin u)) w| ≤
      2 * (6 * ((2 * C + 1) * τ)) :=
    abs_clm_le_two _ (fun v hv => abs_fderiv_cost_le (H.V_unit _) H.small
      (Data.mean_spin_near H hu _) hv) hw
  rw [abs_mul, abs_of_nonneg (H.Q_nonneg _ _)]
  refine (mul_le_mul hQ1 h (abs_nonneg _) zero_le_one).trans ?_
  linarith [H.small]

/-- The size of the derivative at one site. -/
theorem abs_fderiv_energy_le (H : D.Bounds τ C Km K0 R1 1 Γ ξ) (hb : 1 ≤ D.b)
    (hR : 0 ≤ R1) {u : g.X → Amb d} (hu : u ∈ Data.box τ) (x : g.X) {w : Amb n}
    (hw : ‖w‖ ≤ 2) :
    |fderiv ℝ (energy D) (D.T.spin u) (Pi.single x w)| ≤ 2 * K0 + 2 * R1 + 4 := by
  obtain ⟨q, hq, he⟩ := Data.exists_config H hu
  have h1 : |⟪∑ y, D.K x y • D.T.spin u y, w⟫| ≤ 2 * K0 := by
    have hs : ‖∑ y, D.K x y • D.T.spin u y‖ ≤ K0 := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun y _ => ?_).trans (H.K_mass x))
      rw [norm_smul, Real.norm_eq_abs, D.T.norm_spin (Data.lt_one_of_box H hu y), mul_one]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul hs hw (norm_nonneg _) ((norm_nonneg _).trans hs)
  have h2 : |fderiv ℝ D.rem (D.T.spin u) (Pi.single x w)| ≤ 2 * R1 := by
    have h := abs_clm_le_two ((fderiv ℝ D.rem (D.T.spin u)).comp
      (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb n) x))
      (c := R1 * τ ^ 2) (fun v hv => by
        have h := H.rem_one q hq x v hv
        rwa [he] at h) hw
    have hτ : τ ^ 2 ≤ 1 := pow_le_one₀ H.τ_pos.le H.τ_le
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR hτ) zero_le_two)
  have h3 := abs_block_term H hu x hw
  have h4 : |fderiv ℝ D.lz (D.T.spin u) (Pi.single x w) / D.b| ≤ 2 := by
    have h := abs_clm_le_two ((fderiv ℝ D.lz (D.T.spin u)).comp
      (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb n) x))
      (c := 1) (fun v hv => by
        have h := H.lz_one q hq x v hv
        rwa [he] at h) hw
    rw [mul_one] at h
    rw [abs_div, abs_of_pos H.b_pos]
    exact (div_le_self (abs_nonneg _) hb).trans h
  rw [fderiv_energy H hu]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
  linarith

/-- Kinetic entries reach a field which vanishes near the site only through their tail. -/
private theorem abs_quad_far (x : g.X) (K : Matrix g.X g.X ℝ) {p p' : g.X → Amb n}
    (hp : ∀ y, ‖p y‖ ≤ 1) (hp' : ∀ y, ‖p' y‖ ≤ 1) {B c S : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hK : ∀ y, |K x y| ≤ B * Real.exp (-2 * c * siteDist x y))
    (hS : ∑ y, Real.exp (-c * siteDist x y) ≤ S) (l : ℕ)
    (hag : ∀ y, siteDist x y < l → p y = p' y) {w : Amb n} (hw : ‖w‖ ≤ 2) :
    |⟪∑ y, K x y • p y, w⟫ - ⟪∑ y, K x y • p' y, w⟫| ≤
      4 * B * S * Real.exp (-c * l) := by
  have hterm (y : g.X) : ‖K x y • (p y - p' y)‖ ≤
      2 * B * Real.exp (-c * l) * Real.exp (-c * siteDist x y) := by
    by_cases hy : siteDist x y < l
    · rw [hag y hy, sub_self, smul_zero, norm_zero]
      positivity
    · have hl : (l : ℝ) ≤ siteDist x y := by exact_mod_cast not_lt.mp hy
      have hdiff : ‖p y - p' y‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [hp y, hp' y])
      have he : Real.exp (-2 * c * siteDist x y) ≤
          Real.exp (-c * l) * Real.exp (-c * siteDist x y) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hl hc
        linarith
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul ((hK y).trans (mul_le_mul_of_nonneg_left he hB)) hdiff
        (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
  have hs : ‖∑ y, K x y • (p y - p' y)‖ ≤ 2 * B * S * Real.exp (-c * l) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun y _ => hterm y).trans ?_)
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_
    ring
  rw [← inner_sub_left, ← sum_sub_distrib]
  simp only [← smul_sub]
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul hs hw (norm_nonneg _) ((norm_nonneg _).trans hs)).trans_eq ?_
  ring

/-- Two derivatives at a site near which the spin fields and the block spins agree. -/
theorem abs_fderiv_energy_sub_le (H : D.Bounds τ C Km K0 R1 Ch Γ ξ)
    (H' : D'.Bounds τ C Km K0 R1 Ch Γ ξ) (hK : D'.K = D.K) (hrem : D'.rem = D.rem)
    (hφ : D'.φ = D.φ) (hbb : D'.b = D.b) (hb : 1 ≤ D.b) {u u' : g.X → Amb d}
    (hu : u ∈ Data.box τ) (hu' : u' ∈ Data.box τ) (x : g.X) {w : Amb n} (hw : ‖w‖ ≤ 2)
    {B c S R T : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hKdec : ∀ y, |D.K x y| ≤ B * Real.exp (-2 * c * siteDist x y))
    (hS : ∑ y, Real.exp (-c * siteDist x y) ≤ S) (l : ℕ)
    (hag : ∀ y, siteDist x y < l → D.T.spin u y = D'.T.spin u' y)
    (hblock : ∀ y, g.index y = g.index x → D.T.spin u y = D'.T.spin u' y)
    (hV : D'.V (g.index x) = D.V (g.index x))
    (hR : |fderiv ℝ D.rem (D.T.spin u) (Pi.single x w) -
      fderiv ℝ D.rem (D'.T.spin u') (Pi.single x w)| ≤ R)
    (hT : |fderiv ℝ D.lz (D.T.spin u) (Pi.single x w) -
      fderiv ℝ D'.lz (D'.T.spin u') (Pi.single x w)| ≤ T) :
    |fderiv ℝ (energy D) (D.T.spin u) (Pi.single x w) -
      fderiv ℝ (energy D') (D'.T.spin u') (Pi.single x w)| ≤
        4 * B * S * Real.exp (-c * l) + R + T := by
  have hmean : meanL g D.φ (g.index x) (D'.T.spin u') =
      meanL g D.φ (g.index x) (D.T.spin u) := by
    rw [meanL_apply, meanL_apply]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : g.index y = g.index x
    · rw [hblock y hy]
    · rw [Q_eq_zero g D.φ hy, zero_smul, zero_smul]
  have hquad := abs_quad_far x D.K (p := D.T.spin u) (p' := D'.T.spin u')
    (fun y => (D.T.norm_spin (Data.lt_one_of_box H hu y)).le)
    (fun y => (D'.T.norm_spin (Data.lt_one_of_box H' hu' y)).le) hB hc hKdec hS l hag hw
  have hlz : |fderiv ℝ D.lz (D.T.spin u) (Pi.single x w) / D.b -
      fderiv ℝ D'.lz (D'.T.spin u') (Pi.single x w) / D.b| ≤ T := by
    rw [← sub_div, abs_div, abs_of_pos H.b_pos]
    exact (div_le_self (abs_nonneg _) hb).trans hT
  rw [fderiv_energy H hu, fderiv_energy H' hu', hK, hrem, hφ, hbb, hV, hmean]
  have key (a a' r r' k z z' : ℝ) : a + r + k - z - (a' + r' + k - z') =
      (a - a') + (r - r') - (z - z') := by ring
  rw [key]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hquad hR)) hlz)

end SigmaModel.CentreChangeDecay
