module

public import SigmaModel.Statements.Hist.Kernels
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Compact.Minimum.Chart
public import SigmaModel.Proofs.Compact.PassExtension.Calculus

/-!
# Ambient regular integrand

The residual support permits smooth extension by zero in the fine integration variable,
as used in P2:L1876–1878, L2481, L2501 and L2602.
-/

public section

namespace SigmaModel.HistoryRegularIntegral

open Compact Hist CompactMinimumTools Set Filter
open scoped Topology

noncomputable section

open Classical

/-- Data for the regular factor on the coarse chart of radius `ρ`. -/
structure RegularData (g : Grid) (n : ℕ) where
  φ : ℝ → ℝ
  t : Tests
  b : ℝ
  U : Config g.X n → ℝ
  S : Config g.Y n → Config g.X n
  Z : State g.X g.Y n → ℝ
  ρ : ℝ
  ρ' : ℝ
  valid : t.Valid
  margin : ρ' < t.τ
  smoothU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart t.τ))
  smoothS : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V x => (S V x : Amb n)))
    (ambientChart (chart ρ))
  smoothZ : Hist.SmoothOn Z {r | r.1 ∈ chart t.τ}
  residual : ∀ V ∈ chart ρ, ∀ q, (∀ x, residualChord q (S V) x ≤ 2 * t.σ) →
    q ∈ chart ρ' ∧ ∀ Y, 1 / 2 < ‖g.mean φ q Y‖

variable {g : Grid} {n : ℕ}

abbrev Fine (g : Grid) (n : ℕ) := g.X → Amb n
abbrev Coarse (g : Grid) (n : ℕ) := g.Y → Amb n

namespace RegularData

variable (A : RegularData g n)

@[expose] def packed (p : Coarse g n × Fine g n) : (g.X ⊕ g.Y) → Amb n :=
  Sum.elim p.2 p.1

theorem packed_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (packed (g := g) (n := n)) := by
  rw [contDiff_pi]
  intro i
  cases i with
  | inl x => exact (contDiff_apply ℝ (Amb n) x).comp contDiff_snd
  | inr Y => exact (contDiff_apply ℝ (Amb n) Y).comp contDiff_fst

private def diff (p : Coarse g n × Fine g n) (x : g.X) : Amb n :=
  hat (p.2 x) - normalizedExtension (fun V y => (A.S V y : Amb n)) p.1 x

private def noise (p : Coarse g n × Fine g n) (Y : g.Y) : Amb n :=
  hat (p.1 Y) - hat (CompactPass.ambientMean A.φ (fun x => hat (p.2 x)) Y)

private def raw (p : Coarse g n × Fine g n) : ℝ :=
  Real.exp (-A.b * (normalizedExtension A.U p.2 + (∑ Y, ‖A.noise p Y‖ ^ 2 / 2) +
    A.t.ζ * ∑ x, A.t.B (A.t.kpen * A.t.δ) ‖A.diff p x‖)) *
  normalizedExtension (A.Z ∘ splitState) (packed p) *
  ∏ x, A.t.ξ ‖A.diff p x‖

/-- Zero extension of the regular integrand in the fine integration variable. -/
def kernel (p : Coarse g n × Fine g n) : ℝ :=
  if p.2 ∈ ambientChart (chart A.t.τ) then A.raw p else 0

private theorem diff_eq (p : Coarse g n × Fine g n)
    (hV : ∀ Y, p.1 Y ≠ 0) (hq : ∀ x, p.2 x ≠ 0) (x : g.X) :
    A.diff p x =
      ((unitSpin (p.2 x) (hq x) : Sph n) : Amb n) -
        (A.S (fun Y => unitSpin (p.1 Y) (hV Y)) x : Amb n) := by
  rw [diff, normalizedExtension_apply _ _ hV]
  rfl

private theorem raw_eq (p : Coarse g n × Fine g n)
    (hV : ∀ Y, p.1 Y ≠ 0) (hq : ∀ x, p.2 x ≠ 0) :
    A.raw p = g.regularIntegrand A.φ A.t A.b A.U A.S A.Z
      (fun x => unitSpin (p.2 x) (hq x)) (fun Y => unitSpin (p.1 Y) (hV Y)) := by
  have hp : ∀ z, packed p z ≠ 0 := by
    intro z
    cases z with
    | inl x => exact hq x
    | inr Y => exact hV Y
  unfold raw Grid.regularIntegrand
  rw [normalizedExtension_apply _ _ hq, normalizedExtension_apply _ _ hp]
  simp only [Grid.Wzero, Tests.Dres, residualChord, noise, Grid.noiseChord, Grid.mean,
    diff_eq A p hV hq, Function.comp_apply, splitState]
  rfl

private theorem diff_smooth {p : Coarse g n × Fine g n}
    (hV : p.1 ∈ ambientChart (chart A.ρ)) (hq : ∀ x, p.2 x ≠ 0) (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => A.diff z x) p := by
  have hS := A.smoothS.contDiffAt
    ((isOpen_ambientChart (isOpen_chart A.ρ)).mem_nhds hV)
  have hsx := (contDiff_apply ℝ (Amb n) x).contDiffAt.comp p (hS.comp p contDiffAt_fst)
  exact ((hat_contDiffAt (hq x)).comp p
    ((contDiff_apply ℝ (Amb n) x).contDiffAt.comp p contDiffAt_snd)).sub hsx


private theorem raw_smooth {p : Coarse g n × Fine g n}
    (hV : p.1 ∈ ambientChart (chart A.ρ)) (hq : p.2 ∈ ambientChart (chart A.t.τ))
    (hm : ∀ Y, CompactPass.ambientMean A.φ (fun x => hat (p.2 x)) Y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) A.raw p := by
  have hU := (A.smoothU.contDiffAt
    ((isOpen_ambientChart (isOpen_chart A.t.τ)).mem_nhds hq)).comp p contDiffAt_snd
  have hZchart : packed p ∈ ambientChart (splitState ⁻¹' {r | r.1 ∈ chart A.t.τ}) := by
    obtain ⟨hV0, _⟩ := hV
    obtain ⟨hq0, hq⟩ := hq
    refine ⟨Sum.rec hq0 hV0, ?_⟩
    exact hq
  have hopen : IsOpen (splitState ⁻¹' {r : State g.X g.Y n | r.1 ∈ chart A.t.τ}) := by
    change IsOpen ((fun q : Config (g.X ⊕ g.Y) n => fun x => q (.inl x)) ⁻¹' chart A.t.τ)
    apply (isOpen_chart A.t.τ).preimage
    exact continuous_pi fun x => continuous_apply (Sum.inl x : g.X ⊕ g.Y)
  have hZ := (A.smoothZ.contDiffAt
    ((isOpen_ambientChart hopen).mem_nhds hZchart)).comp p packed_smooth.contDiffAt
  have hhatQ (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => hat (z.2 x)) p :=
    (hat_contDiffAt (hq.choose x)).comp (g := @hat n) p
      ((contDiff_apply ℝ (Amb n) x).contDiffAt.comp p contDiffAt_snd)
  have hnoise (Y : g.Y) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => ‖A.noise z Y‖ ^ 2 / 2) p := by
    have hhatV : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => hat (z.1 Y)) p :=
      (hat_contDiffAt (hV.choose Y)).comp (g := @hat n) p
      ((contDiff_apply ℝ (Amb n) Y).contDiffAt.comp p contDiffAt_fst)
    have hmean := CompactPass.ambientMean_smooth A.φ _ p hhatQ Y
    have hhatMean : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z => hat (CompactPass.ambientMean A.φ (fun x => hat (z.2 x)) Y)) p :=
      (hat_contDiffAt (hm Y)).comp (g := @hat n) p hmean
    have hv : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => A.noise z Y) p := hhatV.sub hhatMean
    exact (ContDiffAt.norm_sq (𝕜 := ℝ) hv).div_const (2 : ℝ)
  have hd := A.valid
  have hdδ : 0 < A.t.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpen (x : g.X) := (CompactPass.penalty_norm_smooth A.t (mul_pos hd.2.1 hdδ) n
    ).contDiffAt.comp p (A.diff_smooth hV hq.choose x)
  have hwall (x : g.X) := (CompactPass.wall_norm_smooth A.t hd n).contDiffAt.comp p
    (A.diff_smooth hV hq.choose x)
  exact ((((contDiffAt_const.mul ((hU.add (ContDiffAt.sum fun Y _ => hnoise Y)).add
    (contDiffAt_const.mul (ContDiffAt.sum fun x _ => hpen x)))).exp).mul hZ).mul
    (contDiffAt_prod fun x _ => hwall x))

private theorem wall_zero {r : ℝ} (hr : 2 * A.t.σ < r) : A.t.ξ r = 0 := by
  have hσ : 0 < A.t.σ := A.valid.2.2.2.2.2.2.2.2.2.2.1
  have hs := pow_lt_pow_left₀ hr (show 0 ≤ 2 * A.t.σ by positivity) (by decide : 2 ≠ 0)
  have h : ¬ r ^ 2 / 2 < 2 * A.t.σ ^ 2 := by nlinarith
  simp [Tests.ξ, h]

private theorem kernel_zero {p : Coarse g n × Fine g n} {x : g.X}
    (h : 2 * A.t.σ < ‖A.diff p x‖) : A.kernel p = 0 := by
  have hp : ∏ y, A.t.ξ ‖A.diff p y‖ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ x) (A.wall_zero h)
  simp [kernel, raw, hp]

/-- The kernel is smooth even at the fine chart boundary, by the residual margin. -/
theorem kernel_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) A.kernel
      (ambientChart (chart A.ρ) ×ˢ ambientChart (univ : Set (Config g.X n))) := by
  intro p hp
  have hV : p.1 ∈ ambientChart (chart A.ρ) := hp.1
  have hq : ∀ x, p.2 x ≠ 0 := hp.2.choose
  apply ContDiffAt.contDiffWithinAt
  by_cases h : ∀ x, ‖A.diff p x‖ ≤ 2 * A.t.σ
  · have hm := A.residual _ hV.choose_spec (fun x => unitSpin (p.2 x) (hq x))
      (fun x => by simpa only [A.diff_eq p hV.choose hq x, residualChord] using h x)
    have hqa : p.2 ∈ ambientChart (chart A.t.τ) :=
      ⟨hq, fun e => (hm.1 e).trans A.margin⟩
    have hn (Y : g.Y) : CompactPass.ambientMean A.φ (fun x => hat (p.2 x)) Y ≠ 0 := by
      apply norm_pos_iff.mp
      exact (by norm_num : (0 : ℝ) < 1 / 2).trans (hm.2 Y)
    apply (A.raw_smooth hV hqa hn).congr_of_eventuallyEq
    have hnear : {z : Coarse g n × Fine g n | z.2 ∈ ambientChart (chart A.t.τ)} ∈ 𝓝 p :=
      ((isOpen_ambientChart (isOpen_chart A.t.τ)).preimage continuous_snd).mem_nhds hqa
    filter_upwards [hnear] with z hz
    exact ite_eq_left hz
  · push Not at h
    obtain ⟨x, hx⟩ := h
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt
      (A.diff_smooth hV hq x).continuousAt.norm hx] with z hz
    exact A.kernel_zero hz


/-- Restricting the fine variable to the sphere recovers the chart indicator. -/
theorem kernel_spin (v : Coarse g n) (hv : ∀ Y, v Y ≠ 0) (q : Config g.X n) :
    A.kernel (v, fun x => (q x : Amb n)) =
      (chart A.t.τ).indicator
        (fun p => g.regularIntegrand A.φ A.t A.b A.U A.S A.Z p
          (fun Y => unitSpin (v Y) (hv Y))) q := by
  have he (h : ∀ x, (q x : Amb n) ≠ 0) :
      (fun x => unitSpin (q x : Amb n) (h x)) = q := by
    funext x
    exact Subtype.ext (hat_coe (q x))
  by_cases hq : q ∈ chart A.t.τ
  · have h := chart_ambient_coe _ hq
    rw [kernel, ite_eq_left h, indicator_of_mem hq, A.raw_eq _ hv (fun x => spin_ne_zero (q x)),
      he]
  · have h : (fun x => (q x : Amb n)) ∉ ambientChart (chart A.t.τ) := by
      rintro ⟨hn, hm⟩
      exact hq (he hn ▸ hm)
    rw [kernel, ite_eq_right h, indicator_of_notMem hq]


/-- Change the partition function while retaining the incoming energy and walls. -/
@[expose] def withPartition (Z : State g.X g.Y n → ℝ)
    (hZ : Hist.SmoothOn Z {r | r.1 ∈ chart A.t.τ}) : RegularData g n :=
  { A with Z := Z, smoothZ := hZ }

private theorem smooth_one : Hist.SmoothOn (fun _ : State g.X g.Y n => 1)
    {r | r.1 ∈ chart A.t.τ} := by
  refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
  rw [normalizedExtension_apply _ _ hv.choose]
  rfl

/-- The residual and energy part of the integrand. -/
def baseKernel : Coarse g n × Fine g n → ℝ :=
  (A.withPartition (fun _ => 1) A.smooth_one).kernel

theorem baseKernel_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) A.baseKernel
      (ambientChart (chart A.ρ) ×ˢ ambientChart (univ : Set (Config g.X n))) :=
  (A.withPartition _ A.smooth_one).kernel_smooth

theorem kernel_withPartition (Z : State g.X g.Y n → ℝ)
    (hZ : Hist.SmoothOn Z {r | r.1 ∈ chart A.t.τ}) (p : Coarse g n × Fine g n)
    (hV : ∀ Y, p.1 Y ≠ 0) :
    (A.withPartition Z hZ).kernel p =
      A.baseKernel p * normalizedExtension (Z ∘ splitState) (packed p) := by
  by_cases hq : p.2 ∈ ambientChart (chart A.t.τ)
  · have hp : ∀ z, packed p z ≠ 0 := by
      intro z
      cases z with
      | inl x => exact hq.choose x
      | inr Y => exact hV Y
    have h₁ : normalizedExtension ((fun _ : State g.X g.Y n => (1 : ℝ)) ∘ splitState)
        (packed p) = 1 := normalizedExtension_apply _ _ hp
    simp only [kernel, baseKernel, withPartition, hq, ite_true, raw, noise, diff, h₁, mul_one]
    ring
  · simp [kernel, baseKernel, withPartition, hq]

/-- At points beyond the fine chart, the wall makes the integrand locally zero,
with the same neighbourhood for every partition function. -/
theorem kernel_eventually_zero {p : Coarse g n × Fine g n}
    (hV : p.1 ∈ ambientChart (chart A.ρ)) (hq : ∀ x, p.2 x ≠ 0)
    (hFine : p.2 ∉ ambientChart (chart A.t.τ)) :
    ∀ᶠ z in 𝓝 p, ∀ Z hZ, (A.withPartition Z hZ).kernel z = 0 := by
  have h : ∃ x, 2 * A.t.σ < ‖A.diff p x‖ := by
    by_contra hn
    push Not at hn
    have hm := A.residual _ hV.choose_spec (fun x => unitSpin (p.2 x) (hq x))
      (fun x => by simpa only [A.diff_eq p hV.choose hq x, residualChord] using hn x)
    exact hFine ⟨hq, fun e => (hm.1 e).trans A.margin⟩
  obtain ⟨x, hx⟩ := h
  filter_upwards [continuousAt_const.eventually_lt
    (A.diff_smooth hV hq x).continuousAt.norm hx] with z hz
  intro Z hZ
  exact (A.withPartition Z hZ).kernel_zero hz

end RegularData
end

end SigmaModel.HistoryRegularIntegral
