module

public import SigmaModel.Proofs.Cal.CancelRecursion.Level
public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Statements.Stiff.Inverse
import SigmaModel.Proofs.Stiff.RegularOutput.Geometry
import SigmaModel.Proofs.Stiff.ChainConditional
import SigmaModel.Proofs.Hist.PartitionSmooth.Closed.HistoryPartitionSmooth
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Hist.Rotation.Proof
import SigmaModel.Proofs.Hist.Symmetry.Proof

/-!
# The data of the chain as the data of a residual average, for `CalCancelRecursion`
Residual support (P2:L4889, P2:L2481), smoothness and symmetries (P2:L1864, L1878, L4875, L4902)
of one step of the reference chain.
-/

public section

open MeasureTheory Set

namespace SigmaModel.CalCancelRecursion

open Compact Stiff Cal Hist CompactMinimumTools HistoryRegularIntegral

/-- The reference grids have no remainder. -/
theorem reference_regular {s : Schedule} (hs : s.Valid) (i : Fin s.J) :
    (s.grid hs true i).remainder = 0 := by
  change s.sideAt true i - s.L * s.sideAt true (i + 1) = 0
  simp only [Schedule.sideAt, referenceSide, ite_true]
  have h : s.J - (i : ℕ) = (s.J - (i + 1)) + 1 := by omega
  rw [h, pow_succ]
  refine Nat.sub_eq_zero_of_le (le_of_eq ?_)
  ring

/-- The residual support condition on a general number of spin components, P2:L2481. -/
theorem support_general {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ {Cc ac : ℝ}, 0 < Cc → 0 < ac →
      ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧
      ∀ {g : Grid} {n : ℕ}, 1 ≤ n → ∀ {j : ℕ} {c b : ℝ} {φ : ℝ → ℝ} {t : Tests}
        {I : Incoming g n} {S Sstar : Config g.Y n → Config g.X n} {Ader : ℕ → ℝ},
        g.L = L → g.Legal → IsBump φ → t.Valid → I.K.transpose = I.K →
        (∀ f : g.X → ℝ, c * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤
          quadratic (g.A φ I.K) f) →
        0 ≤ c →
        (∀ x, ∑ y, |g.A φ I.K x y| * (siteDist x y : ℝ)^2 *
          Real.exp (a * siteDist x y / g.L) ≤ B) →
        g.A φ I.K * g.P φ I.K = (g.Q φ).transpose →
        (∀ x, ∑ Y, g.P φ I.K x Y = 1) → g.PredictionBound φ I.K a B →
        CompactCentreEstimates g φ I b t.τ t.kpen t.δ t.σ Cc ac Ader j Sstar S →
        ConditionalRadii t τ₀ σ₀ →
        ∀ V ∈ chart (2 * t.τ), ∀ q : Config g.X n,
          (∀ x, residualChord q (S V) x ≤ 2 * t.σ) →
            q ∈ chart (t.τ / 2) ∧ ∀ Y, 1 / 2 < ‖g.mean φ q Y‖ := by
  obtain ⟨L₀, hL₀, h⟩ := RegularOutput.support_bounds hB ha
  refine ⟨L₀, hL₀, fun L hL Cc ac hCc hac => ?_⟩
  obtain ⟨τ₀, σ₀, hτ₀, -, hσ₀, -, h⟩ := h L hL hCc hac
  refine ⟨τ₀, σ₀, hτ₀, hσ₀, ?_⟩
  intro g n hn j c b φ t I S Sstar Ader hgL hg hφ ht hK hlow hc hmom hAP hsum hpred hcent
    hrad V hV q hq
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨χ₁⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨χ₂⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  have hσ : 0 < t.σ := sigma_pos ht
  obtain ⟨χ₃⟩ := CompactPassProfileExists.proof (2*t.σ^2) (4*t.σ^2)
    (by nlinarith [sq_pos_of_pos hσ])
  obtain ⟨χ₄⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  let D : ConditionalData g d := ⟨φ, t, b, I, S, fun _ => 1, χ₁, χ₂, χ₃, χ₄⟩
  have hsymm : (g.A φ I.K).transpose = g.A φ I.K := by
    unfold Grid.A
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hK]
  have hprec : D.Precision c B a := by
    refine ⟨hsymm, fun f => ?_, hmom, hAP, hsum, hpred⟩
    refine le_trans ?_ (hlow f)
    have hdir : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change c / (g.L : ℝ)^2 * ∑ x, f x^2 ≤ _
    rw [mul_add, div_mul_eq_mul_div, mul_div_assoc]
    nlinarith [mul_nonneg hc hdir]
  exact (h (D := D) hgL hg hφ hprec hcent hrad V hV).2 q hq

/-- `ChainConditional.rotation_input` on a general number of spin components, in the form in
which its four conclusions feed `HistoryRotation`. -/
theorem step_rotation {g : Grid} {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} {t : Tests} (ht : t.Valid)
    {p : Hist.StepData g.X g.Y g.Y g.TestLabel n} {U : Config g.X n → ℝ}
    {S : Config g.Y n → Config g.X n} {θ : ℝ} {A : Allocation g}
    (hU : ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart t.τ, U (rotConfig a q) = U q)
    (hS : ∀ V ∈ chart (4 * t.τ), ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
      S (rotConfig a V) = rotConfig a (S V))
    (h : Hist.ObservationStep g p φ t U S θ A)
    (hc : Hist.CutoffGuards (R := g.coarse) (n := n) t) {a : Amb n ≃ₗᵢ[ℝ] Amb n} {P : Prop}
    (k : (∀ r : Hist.State g.X g.Y n, r ∈ p.chart ↔
          (rotConfig a r.1, rotConfig a r.2) ∈ p.chart) →
      (∀ r : Hist.State g.X g.Y n, r ∈ p.output ↔
          (rotConfig a r.1, rotConfig a r.2) ∈ p.output) →
      (∀ r ∈ p.chart, p.energy (rotConfig a r.1, rotConfig a r.2) = p.energy r) →
      (∀ z, ∀ r ∈ p.chart, p.cutoff z (rotConfig a r.1, rotConfig a r.2) = p.cutoff z r) → P) :
    P := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q1, q2, q3, q4⟩ := ChainConditional.rotation_input ht hU hS h hc a
  exact k q1 q2 q3 q4

/-- The data of a step of the reference chain. -/
theorem exists_level {r : Rules} (hr : r.Valid) {τ₀ σ₀ : ℝ}
    (hsupp : ∀ {g : Grid} {n : ℕ}, 1 ≤ n → ∀ {j : ℕ} {c b : ℝ} {φ : ℝ → ℝ} {t : Tests}
        {I : Incoming g n} {S Sstar : Config g.Y n → Config g.X n} {Ader : ℕ → ℝ},
        g.L = r.L → g.Legal → IsBump φ → t.Valid → I.K.transpose = I.K →
        (∀ f : g.X → ℝ, c * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤
          quadratic (g.A φ I.K) f) →
        0 ≤ c →
        (∀ x, ∑ y, |g.A φ I.K x y| * (siteDist x y : ℝ)^2 *
          Real.exp (r.aPred * siteDist x y / g.L) ≤ r.B) →
        g.A φ I.K * g.P φ I.K = (g.Q φ).transpose →
        (∀ x, ∑ Y, g.P φ I.K x Y = 1) → g.PredictionBound φ I.K r.aPred r.B →
        CompactCentreEstimates g φ I b t.τ t.kpen t.δ t.σ r.Cc r.ac Ader j Sstar S →
        ConditionalRadii t τ₀ σ₀ →
        ∀ V ∈ chart (2 * t.τ), ∀ q : Config g.X n,
          (∀ x, residualChord q (S V) x ≤ 2 * t.σ) →
            q ∈ chart (t.τ / 2) ∧ ∀ Y, 1 / 2 < ‖g.mean φ q Y‖)
    (hrad : ConditionalRadii r.t τ₀ σ₀) {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (hC : r.ChainInput D) (i : Fin s.J) :
    ∃ A : RegularData (s.grid hs true i) s.n, Good A ∧ A.φ = r.φ ∧ A.t = r.t ∧
      A.b = D.b i.val ∧ A.U = (D.laws true).U i.castSucc ∧ A.S = (D.laws true).centres i ∧
      A.Z = (D.laws true).Zstep i := by
  unfold Rules.Valid at hr
  obtain ⟨hn3, hL10, -, hφ, ht, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcpos, -, -,
    -, -, -, -, -, -, hCm, hcD, hcP, -⟩ := hr
  obtain ⟨hsn, hsL, -, -, -, -, hhist, hlev, hobs, -, hsym, hguard, -⟩ := hC
  set g := s.grid hs true i with hg
  have hreg0 : g.remainder = 0 := reference_regular hs i
  have hgL : g.L = r.L := hsL
  have hsn3 : 3 ≤ s.n := hsn ▸ hn3
  have hτ : 0 < r.t.τ := by
    have := ht
    unfold Tests.Valid at this
    exact this.2.2.2.2.1
  obtain ⟨hlegal, hquad, hlow, hmom, hAP, hpred, hsum, -, ⟨Sstar, hcent⟩, href⟩ := hobs true i
  have href := href rfl
  have hlocal : g.LocalCentres r.t.τ r.j ((D.laws true).centres i) := hcent.2.1
  have hstepReg := ((hlev i.castSucc).1 true).1
  have hrefsym := (hlev i.castSucc).2.1.1
  have hhist' := (hhist true).2.2.1 i
  let := (D.steps true i).order
  obtain ⟨hprop, hsmooth, hstep, -, -, hZeq⟩ := hhist'
  set p := (D.steps true i).data with hp
  set U := (D.laws true).U i.castSucc with hU
  set S := (D.laws true).centres i with hS
  have hcoarse : 3 ≤ g.coarse := hlegal.1
  have hchart : p.chart = {r' | r'.1 ∈ chart r.t.τ} := hstep.2.2.2.1
  have hZsmooth : Hist.SmoothOn (p.Z ∅) {r' | r'.1 ∈ chart r.t.τ} := by
    have := ((HistoryPartitionSmooth.proof s.n hsn3 r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
      g.coarse hcoarse g.X g.Y g.TestLabel p hprop hsmooth).1 ∅ MeasurableSet.empty).1
    rwa [hchart] at this
  have hZone : ∀ r' ∈ p.chart, 1 ≤ p.Z ∅ r' := fun r' hr'' =>
    ((HistoryNormalisation.proof s.n hsn3 r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
      g.coarse hcoarse g.X g.Y g.TestLabel p hprop hsmooth ∅
      MeasurableSet.empty).2.2.2.2.2 r' hr'').2.1
  have hsub : ambientChart (chart (R := g.coarse) (n := s.n) (2 * r.t.τ)) ⊆
      ambientChart (chart (4 * r.t.τ)) := fun _ hu =>
    ⟨hu.choose, fun e => (hu.choose_spec e).trans_le (by linarith)⟩
  have hSsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V x => (S V x : Amb s.n)))
      (ambientChart (chart (2 * r.t.τ))) := by
    apply contDiffOn_pi.mpr
    intro x
    refine ((hlocal.2.2 x).mono hsub).congr fun v hv => ?_
    rw [normalizedExtension_apply _ _ hv.choose, normalizedExtension_apply _ _ hv.choose]
  have hres : ∀ V ∈ chart (2 * r.t.τ), ∀ q : Config g.X s.n,
      (∀ x, residualChord q (S V) x ≤ 2 * r.t.σ) →
        q ∈ chart (r.t.τ / 2) ∧ ∀ Y, 1 / 2 < ‖g.mean r.φ q Y‖ :=
    hsupp (by omega) hgL hlegal hφ ht hquad.1 hlow hcpos.le hmom hAP hsum hpred hcent hrad
  let A : RegularData g s.n :=
    ⟨r.φ, r.t, D.b i.val, U, S, p.Z ∅, 2 * r.t.τ, r.t.τ / 2, ht, half_lt_self hτ,
      hstepReg.1, hSsmooth, hZsmooth, hres⟩
  have hS_tr : ∀ a : g.Y, ∀ V ∈ chart (4 * r.t.τ), ∀ x,
      S (fun Y => V (Y + a)) x = S V (x + shift g a) := by
    intro a V hV x
    rw [href.1 a V hV x]
    congr 1
    simp only [shift, Nat.cast_mul]
    rfl
  have hZ_rot : ∀ a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n, ∀ q V, q ∈ chart r.t.τ →
      p.Z ∅ (rotConfig a q, rotConfig a V) = p.Z ∅ (q, V) := by
    intro a q V hq
    have hmem : (q, V) ∈ p.chart := by
      rw [hchart]
      exact hq
    exact step_rotation (by omega) ht hstepReg.2.1 hlocal.1 hstep (hguard true i.succ).1
      (fun h1 h2 h3 h4 => ((HistoryRotation.proof s.n hsn3 r.Cmove r.Pmove r.cDrop r.cPath
        hCm hcD hcP g.coarse hcoarse g.X g.Y g.TestLabel p hprop hsmooth (hsym.2.1 true i) a
        h1 h2 h3 h4).2 (q, V) hmem).1)
  have hZ_tr : ∀ a : g.Y, ∀ q V, q ∈ chart r.t.τ →
      p.Z ∅ (fun x => q (x + shift g a), fun Y => V (Y + a)) = p.Z ∅ (q, V) := by
    intro a q V hq
    obtain ⟨T, hT, hobsT, hfine⟩ := hsym.2.2.2.2 i a
    have hmem : (fun x => q (x + shift g a), fun Y => V (Y + a)) ∈ p.chart := by
      rw [hchart]
      exact chart_translate hq _
    have h := ((HistorySymmetry.proof s.n hsn3 r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
      g.coarse hcoarse g.X g.Y g.TestLabel p hprop hsmooth T hT).2 _ hmem).1
    have hact : T.act p (fun x => q (x + shift g a), fun Y => V (Y + a)) = (q, V) := by
      refine Prod.ext (funext fun x => ?_) (funext fun Y => ?_)
      · change q (T.fine.symm x + shift g a) = q x
        have h1 : T.fine (T.fine.symm x) = T.fine.symm x + shift g a := hfine _
        rw [← h1, Equiv.apply_symm_apply]
      · change V (T.observation.symm Y + a) = V Y
        rw [← hobsT, Equiv.apply_symm_apply]
    rw [hact] at h
    exact h.symm
  have hgood : Good A :=
    { n_pos := show 0 < s.n by omega
      radius := rfl
      legal := hlegal
      regular := hreg0
      ten := show 10 ≤ g.L by omega
      bump := hφ
      Z_pos := fun q V hq => one_pos.trans_le (hZone (q, V) (by rw [hchart]; exact hq))
      U_rot := hstepReg.2.1
      S_rot := hlocal.1
      Z_rot := hZ_rot
      U_tr := fun a q hq => hrefsym.1 (shift g a) q hq
      S_tr := hS_tr
      Z_tr := hZ_tr }
  exact ⟨A, hgood, rfl, rfl, rfl, rfl, rfl, hZeq.symm⟩

end SigmaModel.CalCancelRecursion
