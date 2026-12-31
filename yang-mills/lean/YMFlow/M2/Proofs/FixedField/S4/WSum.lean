module

public import YMFlow.M2.Proofs.FixedField.S4.WTay
import YMFlow.Lib.Taylor.XO1

/-!
# l.fixedfield, helper: the terms of `𝒦` along `U^{(t)}`

`U^{(t)} = exp(tA)`, `A = A^{(1)}`, and `U^{(t)} = exp((t - t₀)A) U^{(t₀)}` (`magField_shift`). The entry of `𝒦` at
`t` is `Σ_p h_p(t)`, `h_p = hcurve (fT W p)`; near every `t₀` the term `h_p` is a line in the chart of CF2
(`hterm_eq_phiT`), with the bounds of CF2 `wterm_bound` and `|A_e| ≤ |e_1|`, summable over `p` (`summable_wq`).
So the Taylor coefficients are taken termwise (`taylor_tsum`), and each is `taylor_term` written as a sum over
all `fs` (`taylor_term_tsum`, the terms off `(S + p)ⁿ` vanish by `lam_vanish`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.LatticeSym (natAbs_le_pdist_Fluctuation)
open YMFlow.Lib.Series (fT)
open YMFlow.Lib.Taylor (Gc abs_iteratedDeriv_line_le contDiffAt_line hterm hterm_eq_phiT jet_bound magField_eq_expMul
  norm_rB_le norm_rv_le pdist_le_of_mem_CriticalField prod_norm_β2 rB rB_smul rv rv_eq_zero summable_wq
  taylorCoeff_tsum wq wq_nonneg wterm_bound β2)
open YMFlow.Lib.Torus (dependsOn_shift expSU_add_smul isCk_shift)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_magA1_le (X : Lie N) (hX : ‖X‖ = 1) (e : Link ℤ) : ‖magA1 X e‖ ≤ (pdist e.1 0 : ℝ) := by
  unfold magA1
  split_ifs
  · rw [norm_smul, hX, mul_one, Real.norm_eq_abs]
    have h := natAbs_le_pdist_Fluctuation e.1 0
    rw [Nat.cast_natAbs] at h
    exact_mod_cast h
  · rw [norm_zero]
    exact Nat.cast_nonneg _

theorem pdist_le_of_shift {S : Finset (Link ℤ)} {p : Pt ℤ} {g l : Link ℤ}
    (hg : ((g.1 - p, g.2) : Link ℤ) ∈ S) (hl : ((l.1 - p, l.2) : Link ℤ) ∈ S) :
    (pdist l.1 0 : ℝ) ≤ (1 + (pdist g.1 0 : ℝ)) * (1 + (dOrigin S : ℝ)) := by
  have h2 : pdist l.1 g.1 ≤ dOrigin S := pdist_le_of_mem_CriticalField hl hg
  have h3 := YMFlow.Lib.LatticeSym.pdist_triangle l.1 g.1 0
  have h4 : (pdist l.1 0 : ℝ) ≤ (dOrigin S : ℝ) + (pdist g.1 0 : ℝ) := by exact_mod_cast h3.trans (by omega)
  have hd : (0 : ℝ) ≤ dOrigin S := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ pdist g.1 0 := Nat.cast_nonneg _
  nlinarith

theorem norm_rB_A1_le (X : Lie N) (hX : ‖X‖ = 1) (S : Finset (Link ℤ)) (p : Pt ℤ) (g : Link ℤ)
    (hg : ((g.1 - p, g.2) : Link ℤ) ∈ S) :
    ‖rB S p (magA1 X)‖ ≤ (1 + (pdist g.1 0 : ℝ)) * (1 + (dOrigin S : ℝ)) := by
  have hd : (0 : ℝ) ≤ dOrigin S := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ pdist g.1 0 := Nat.cast_nonneg _
  refine norm_rB_le S p _ (by positivity) fun l hl => ?_
  refine (norm_magA1_le X hX _).trans ?_
  exact pdist_le_of_shift (l := ((l.1 + p, l.2) : Link ℤ)) hg (by simpa using hl)

/-- **The Taylor coefficients of `Σ_p h_p` are taken termwise.** -/
theorem taylor_tsum (W : LocalTerms N c Cj) (X : Lie N) (hX : ‖X‖ = 1) (g g' : Link ℤ) (u u' : Lie N) (n : ℕ) :
    taylorCoeff n (fun t => ∑' p : Pt ℤ × Finset (Link ℤ), hcurve (fT W p) g g' u u' (magA1 X) t) =
      ∑' p : Pt ℤ × Finset (Link ℤ), taylorCoeff n (hcurve (fT W p) g g' u u' (magA1 X)) := by
  obtain ⟨δ, C, hδ, hC, hW⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 2 n
  obtain ⟨δ', C', hδ', -, hJ⟩ := jet_bound (N := N) 2
  set A := magA1 X with hA
  have key : ∀ (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ),
      hcurve (fT W q) g g' u u' A =ᶠ[𝓝 t₀]
        fun t => YMFlow.Lib.Taylor.phiT (W.a q.2) q.2 (translate q.1 (magField X t₀)) (β2 q.2 q.1 g g' u u')
          ((t - t₀) • rB q.2 q.1 A) := by
    intro q t₀
    have hc : Tendsto (fun t : ℝ => ‖(t - t₀) • rB q.2 q.1 A‖) (𝓝 t₀) (𝓝 0) := by
      have hcn : Continuous fun t : ℝ => ‖(t - t₀) • rB q.2 q.1 A‖ := by fun_prop
      simpa using hcn.tendsto t₀
    filter_upwards [hc.eventually (gt_mem_nhds hδ')] with t ht
    have hD := (hJ q.2 (W.a q.2) (W.dep q.2) (W.smooth q.2) (translate q.1 (magField X t₀))
      (rB q.2 q.1 ((t - t₀) • A)) (by rw [rB_smul]; exact ht)).1
    have h1 : hcurve (fT W q) g g' u u' A t = hterm (W.a q.2) q.1 (magField X t) g g' u u' := by
      rw [show magField X t = expMul (t • magA1 X) 1 from funext fun e => by
        rw [YMFlow.Lib.Taylor.magField_eq_expMul]; simp [expMul]]
      rfl
    rw [h1, Lib.Taylor.magField_shift X t t₀, hterm_eq_phiT _ _ (W.dep q.2) _ _ _ _ _ _ _ hD, rB_smul]
    rfl
  have hcd : ∀ (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ),
      ContDiffAt ℝ n (YMFlow.Lib.Taylor.phiT (W.a q.2) q.2 (translate q.1 (magField X t₀)) (β2 q.2 q.1 g g' u u')) 0 :=
    fun q t₀ => (hW W q.2 _ _ 0 (by rw [norm_zero]; exact hδ) n le_rfl).1
  set P : ℝ := (pdist g.1 0 : ℝ) with hPdef
  have hP : 0 ≤ P := Nat.cast_nonneg _
  have hu : ∀ i ≤ n, Summable (fun q => C * (‖u‖ * ‖u'‖) * (1 + P) ^ i *
      wq W (2 + n) (4 * (2 + n) + i) g q) := fun i _ =>
    (summable_wq W (2 + n) (4 * (2 + n) + i) g).mul_left _
  have hbd : ∀ i ≤ n, ∀ q : Pt ℤ × Finset (Link ℤ), ∀ t₀ : ℝ,
      |iteratedDeriv i (hcurve (fT W q) g g' u u' A) t₀| ≤
        C * (‖u‖ * ‖u'‖) * (1 + P) ^ i * wq W (2 + n) (4 * (2 + n) + i) g q := by
    intro i hi q t₀
    rw [(key q t₀).iteratedDeriv_eq i]
    refine (abs_iteratedDeriv_line_le (hcd q t₀) _ t₀ hi).trans ?_
    have h2 := (hW W q.2 (translate q.1 (magField X t₀)) (β2 q.2 q.1 g g' u u') 0
      (by rw [norm_zero]; exact hδ) i hi).2
    rw [prod_norm_β2] at h2
    have hd0 : (0 : ℝ) ≤ (dOrigin q.2 : ℝ) := Nat.cast_nonneg _
    have hcn : 0 ≤ (cNorm (W.a q.2) q.2 (2 + n)).toReal := ENNReal.toReal_nonneg
    by_cases he : ((g.1 - q.1, g.2) : Link ℤ) ∈ q.2
    · have hw := norm_rB_A1_le X hX q.2 q.1 g he
      have hrv : ‖rv q.2 q.1 g u‖ * ‖rv q.2 q.1 g' u'‖ ≤ ‖u‖ * ‖u'‖ :=
        mul_le_mul (norm_rv_le _ _ _ _) (norm_rv_le _ _ _ _) (norm_nonneg _) (norm_nonneg _)
      have hwq : wq W (2 + n) (4 * (2 + n) + i) g q =
          (1 + (dOrigin q.2 : ℝ)) ^ (4 * (2 + n) + i) * (cNorm (W.a q.2) q.2 (2 + n)).toReal := if_pos he
      have hD := h2.trans (mul_le_mul_of_nonneg_left hrv (by positivity))
      have hwi := pow_le_pow_left₀ (norm_nonneg _) hw i
      rw [hwq]
      have hA0 : 0 ≤ C * ((1 + (dOrigin q.2 : ℝ)) ^ (4 * (2 + n)) * (cNorm (W.a q.2) q.2 (2 + n)).toReal) *
          (‖u‖ * ‖u'‖) := by positivity
      have hM := mul_le_mul hD hwi (pow_nonneg (norm_nonneg _) i) hA0
      refine hM.trans (le_of_eq ?_)
      rw [mul_pow, pow_add]
      ring
    · have h0 : rv q.2 q.1 g u = 0 := rv_eq_zero q.2 q.1 g u he
      have hn0 : ‖rv q.2 q.1 g u‖ = 0 := by rw [h0, norm_zero]
      rw [hn0, zero_mul, mul_zero] at h2
      have h3 := le_antisymm h2 (norm_nonneg _)
      rw [h3, zero_mul]
      exact mul_nonneg (by positivity) (wq_nonneg _ _ _ _ _)
  have hcont : ∀ q : Pt ℤ × Finset (Link ℤ),
      ContDiffOn ℝ n (hcurve (fT W q) g g' u u' A) (Set.Ioo (-1) 1) :=
    fun q t₀ _ => ((contDiffAt_line (hcd q t₀) _ t₀).congr_of_eventuallyEq (key q t₀)).contDiffWithinAt
  exact taylorCoeff_tsum (by norm_num : (-1 : ℝ) < 0) one_pos hcont _ hu fun i hi q t₀ _ => hbd i hi q t₀

/-- One term, as a sum over all `fs`. -/
theorem taylor_term_tsum (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) (g g' : Link ℤ) (u u' : Lie N)
    (A : Field ℤ (Lie N)) (n : ℕ) :
    taylorCoeff n (hcurve (fT W p) g g' u u' A) = (n.factorial : ℝ)⁻¹ * ∑' fs : Fin n → Link ℤ,
      Lam (fun k ls Zs => derivForm (fT W p) (shiftLinks p.1 p.2) k ls Zs) (L0Z g g' fs)
        (tdirsZ g g' u u' fs fun i => A (fs i)) := by
  have hd : DependsOn (fT W p) (shiftLinks p.1 p.2 : Set (Link ℤ)) := dependsOn_shift (W.dep p.2) p.1
  have hck : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (fT W p) (shiftLinks p.1 p.2) := isCk_shift (W.smooth p.2) p.1
  have hG : ∀ k : ℕ, ContDiffAt ℝ k (Gc (fT W p) (shiftLinks p.1 p.2) 1) 0 := by
    intro k
    obtain ⟨δ, C, hδ, -, hJ⟩ := jet_bound (N := N) k
    have h := (hJ (shiftLinks p.1 p.2) (fT W p) hd hck 1 0 (by rw [norm_zero]; exact hδ)).1
    rwa [Prod.mk_zero_zero] at h
  rw [taylor_term hd hG]
  congr 1
  symm
  apply tsum_eq_sum
  intro fs hfs
  rw [Fintype.mem_piFinset] at hfs
  push Not at hfs
  obtain ⟨i, hi⟩ := hfs
  exact lam_vanish g g' u u' fs _ hi

end YMFlow.M2.Proofs.FixedField.S4
