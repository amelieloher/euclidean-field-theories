module

public import Phi44.Proofs.S8a.StepC
public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7b.AdmissibilityPreserved
import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepC.ReferenceMove
import Phi44.Proofs.S8a.StepC.Rows
import Phi44.Proofs.S8a.StepCCont.Hessian
import Phi44.Proofs.S8a.StepCCont.Pointwise
import Phi44.Proofs.S8a.StepCCont.Polynomial
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The mass, remainder, and admissibility after a step (Theorem 8.10) -/

open Filter Topology MeasureTheory Finset Matrix Real
open scoped ContDiff

namespace Phi44.Proofs

public theorem oneStepPartC_of (h1 : OneStep.partA.Stmt) (h2 : QuarticStep.Stmt)
    (h3 : JContraction.partI.Stmt) (h4 : JContraction.partII.Stmt) (h5 : OneStep.partB.Stmt)
    (h6 : InterpolatedStep.Stmt) (h7 : PerturbationCumulants.Stmt) (h8 : GaussianStepTerms.Stmt)
    (h9 : EnergyExpansion.Stmt) (h10 : ReferenceTotals.partRef.Stmt) (h11 : StepKernels.Stmt)
    (h12 : GaussianReference.Stmt) (h13 : AdmissibilityPreserved.Stmt) : OneStep.partC.Stmt := by
  obtain ⟨cm, hcm, Dm, hDm, hMove⟩ := stepC_reference_move h12
  obtain ⟨cr, hcr, Dr, hDr, hRef⟩ := h12
  obtain ⟨ctot, _, Ctot, _, hTot⟩ := h10
  unfold OneStep.partA.Stmt QuarticStep.Stmt OneStep.partB.Stmt InterpolatedStep.Stmt
    PerturbationCumulants.Stmt AdmissibilityPreserved.Stmt at *
  unfold OneStep.partC.Stmt
  filter_upwards [h1,h2,h5,h6,h7,h13] with ρ h1 h2 h5 h6 h7 h13
  filter_upwards [h1,h2,h5,h6,h7,h13] with κ h1 h2 h5 h6 h7 h13
  filter_upwards [h1,h2,h5,h6,h7,h13] with δ h1 h2 h5 h6 h7 h13
  filter_upwards [h1,h2,h5,h6,h7,h13] with Λ h1 h2 h5 h6 h7 h13
  unfold JContraction.partI.Stmt JContraction.partII.Stmt EnergyExpansion.Stmt StepKernels.Stmt at *
  filter_upwards [h1,h2,h3,h4,h5,h6,h7,h9,h11,h13, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < min cr cm / 2 by positivity))] with ρ' h1 h2 h3 h4 h5 h6 h7 h9 h11 h13 hρ' hcρ
  have hρ' : 0 < ρ' := hρ'
  obtain ⟨Cj, hCj, h3⟩ := h3 ρ' ⟨hρ', le_rfl⟩
  obtain ⟨Cj2, hCj2, h4⟩ := h4
  obtain ⟨Rrow, hRrow, hRows⟩ := stepC_weighted_row hρ'
  let Prow := 1 + 9 * (Rrow * Dr)
  let Av := 2 * exp (Dr / 2) * convexExpMass (2 * ρ')
  let B0 := 32 * (Cj2 + Cj 4 + Cj 6 + Cj 8 + 1)
  have heB : ∀ᶠ b : ℕ in atTop, B0 ≤ (b : ℝ) :=
    Filter.eventually_atTop.mpr <| by
      obtain ⟨b, hb⟩ := exists_nat_ge B0
      exact ⟨b, fun n hn => hb.trans (Nat.cast_le.mpr hn)⟩
  filter_upwards [h1,h2,h3,h4,h5,h6,h7,h13, eventually_ge_atTop (3 : ℕ), heB]
    with b h1 h2 h3 h4 h5 h6 h7 h13 hb hb0
  intro ib ho
  obtain ⟨C0, hC0, h1⟩ := h1 ho
  obtain ⟨Cexp, hCexp, hExp⟩ := h9 b hb ho
  obtain ⟨cS, _, Cs, hCs, hS⟩ := h11 b hb ho
  have h3 := h3 ho
  obtain ⟨Cj2late, _, h4⟩ := h4 ho
  have h2 := h2 ho
  have h5 := h5 ho
  have h6 := h6 ho
  have h7 := h7 ho
  let T0 := 2 * Prow * Rrow * Dm * C0
  let θmax := min (1/2) (sqrt ((32 * T0)⁻¹))
  have hθmax : 0 < θmax := by
    dsimp [θmax, T0, Prow]
    exact lt_min (by norm_num) (sqrt_pos_of_pos (by positivity))
  filter_upwards [h1,h2,h5,h6,h7,h13, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hθmax)]
    with θ h1 h2 h5 h6 h7 h13 hθ hθmax'
  have hθ : 0 < θ := hθ
  have hθhalf : θ ≤ 1 / 2 := (hθmax'.trans_le (min_le_left _ _)).le
  filter_upwards [h1,h2,h5,h6,h7,h13] with Λ' h1 h2 h5 h6 h7 h13
  filter_upwards [h1,h2,h5,h6,h7,h13, self_mem_nhdsWithin] with ς h1 h2 h5 h6 h7 h13 hς
  have hς : 0 < ς := hς
  obtain ⟨ε0, h13, hε0⟩ := (h13.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε0 := hε0
  intro Q iQ hQ
  obtain ⟨Ch, hCh, h1⟩ := h1 Q hQ
  obtain ⟨Ccum, hCcum, h7⟩ := h7 Q hQ
  have h2 := h2 Q hQ
  have h5 := h5 Q hQ
  have h6 := h6 Q hQ
  let K0 := 1 + sqrt (Ch * convexExpMass (2*ρ') / ((9/10) * ς^2))
  filter_upwards [eventually_ge_atTop K0] with K hK
  have hpK : 0 < K := lt_of_lt_of_le (by dsimp [K0]; positivity) hK
  intro A hA
  obtain ⟨Ca, hCa, h1⟩ := h1 K hpK A hA
  obtain ⟨Cq, hCq, h2⟩ := h2 K hpK A hA
  obtain ⟨Cca, hCca, h7⟩ := h7 A hA
  have h5 := h5 K hpK A hA
  let Z := 2 * Ca + C0
  let Err := Ca * (1 + A)
  let Move := Ch * Z
  let Mc := 18 * (96 * Rrow * Cs + Rrow * Av * Err + Rrow * Move) + 2 * (b : ℝ)^2
  let R2c := Prow * Rrow * (96 * Cs + Av * Err + Move + 4 * Dm * Ca)
  let R4c := 16 * Cs * (1 + 81 * Cs * (convexExpMass (2 * ρ'))^4) + Cq * (1 + A)
  let Var := Ccum^3
  let R6c := Av * (Var / 2 + Err) + 1
  let R8c := Var / 2 + Err
  have hMc : 0 < Mc := by
    dsimp [Mc, Av, Err, Move, Z]
    have := convexExpMass_pos (show 0 < 2 * ρ' by positivity)
    positivity
  refine ⟨Mc, hMc, ?_⟩
  let K'0 := 1 + 32 * (R2c + R4c + R6c + R8c)
  filter_upwards [h1,h2,h5,eventually_ge_atTop K'0] with K' h1 h2 h5 hK'
  have hpK' : 0 < K' := lt_of_lt_of_le (by
    dsimp [K'0, R2c, R4c, R6c, R8c, Prow, Av, Err, Move, Z, Var]
    have := convexExpMass_pos (show 0 < 2 * ρ' by positivity)
    positivity) hK'
  obtain ⟨Cn, _, h1⟩ := h1
  obtain ⟨Cqn, _, h2⟩ := h2
  obtain ⟨Cg, hCg, h5⟩ := h5
  have h6 := h6 K hpK A hA K' hpK'
  have h7 := h7 K hpK K' hpK'
  clear * - ρ κ δ Λ ρ' b ib θ Λ' ς Q iQ K K' A hQ ho hb hb0 hρ' hcρ hθ hθhalf
    hθmax' hς hK hpK hK' hpK' hA h1 h2 h3 h4 h5 h6 h7 h8 h13 hExp hCexp hTot hRef
    hMove hDr hDm hRows hRrow hCj hCj2 hS hCs hCa hCq hCg hCh hC0 hCcum hCca
    hMc ε0 hε0 B0 θmax K0 K'0 ctot Ctot cS Cj2late
  let Bβ := 81 * Cs * convexExpMass (2*ρ')^4
  let Cr := (b : ℝ)^2 * (1 + A) + 1
  let A2 := Cexp * (6 + Cr) * convexExpMass ρ'
  let us : Fin 10 → ℝ := ![2, K', 2 * (b : ℝ)^2 * (1 + A), (1 + A) * (2 * Ca + C0 * K'),
    10 * (Bβ + Cg * (1 + A)), Ch * K' * (2 * Ca + C0 * K'), Mc * (1 + A),
    (A2 / (9/10*K))^2, (Ch * K' / (9/10*K)^3)^2, 2 * (K / ε0)^2]
  let U0 := ∑ i, us i
  have hus (i : Fin 10) : 0 ≤ us i := by
    fin_cases i <;> dsimp [us, Bβ] <;> positivity
  have hus' (i : Fin 10) : us i ≤ U0 := single_le_sum (fun j _ => hus j) (mem_univ i)
  have hU0 : 0 < U0 := (by norm_num : (0 : ℝ) < 2).trans_le (hus' 0)
  filter_upwards [h1,h2,h5,h6,h7, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (show 0 < 1 / (2 * U0) by positivity))] with g h1 h2 h5 h6 h7 hg
  intro M s m hm H ν r gm a ha hag hwin
  let N := levelSide Q b M (m + 1)
  let t := s.sched m
  let t' := s.sched (m + 1)
  let ρ2 := 2 * ρ'
  let μ₀ := fun z : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) z
  let V₄ := quarticPart b m (b * N) ν t gm
  let W := fun z => jointCumulant (μ₀ z) ![V₄, V₄]
  have hBpos : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hB1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have htEq : t' = (b : ℝ)^2 * t := s.sched_succ (NeZero.ne b) m
  have hc := hwin.2.2.1
  have hrem := hwin.2.2.2.1
  have hgm := hwin.2.2.2.2.1
  have hgmb := hwin.2.2.2.2.2.1
  have hr := hwin.2.2.2.2.2.2.2
  have hν := hc.2.1
  have hN : Even N := hQ.2.2.1.mul_right _
  have hbN : Even (b * N) := hN.mul_left _
  have hIR : 1 ≤ t * ((b * N : ℕ) : ℝ)^2 := hc.1.2.1
  have htpos : 0 < t := hc.1.1.1
  have htm : t ≤ θ / (b : ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hBpos)).2
    rw [mul_comm, ← htEq]
    have hz : (2 * (((m + 1 : ℕ) : ℤ) - s.n)) ≤ 0 := by omega
    exact (mul_le_of_le_one_right s.θ'_pos.le (zpow_le_one_of_nonpos₀ hB1 hz)).trans s.upper
  have htt : t ∈ Set.Ioc 0 ((b : ℝ)^2)⁻¹ := ⟨htpos, htm.trans <|
    (div_le_div_of_nonneg_right (hθhalf.trans (by norm_num)) (sq_nonneg _)).trans_eq (one_div _)⟩
  have ht' : t' ∈ Set.Ioc 0 1 := ⟨s.sched_pos _, by
    rw [htEq]
    have hh := (le_div_iff₀ (sq_pos_of_pos hBpos)).1 htm
    linarith only [hh, hθhalf]⟩
  have ht1 : t ∈ Set.Ioc 0 1 := ⟨htpos, htt.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hB1))⟩
  have hIR' : 1 ≤ t' * (N : ℝ)^2 := s.one_le_sched_mul_sq hQ (by have := s.n_le; omega)
  have h1 := h1 M s m hm H ν r gm a ha hag hwin
  have h2 := h2 M s m hm H ν r gm a ha hag hwin
  have h5 := h5 M s m hm H ν r gm a ha hag hwin
  have h6 := h6 M s m hm H ν r gm a ha hag hwin
  have h7 := h7 M s m hm H ν r gm a ha hag hwin
  have hG := h8 b hb ho N hN m ν hν t htt hIR r gm
  have hStep := hS N hN m ν hν t htt hIR
  have hI0 := h3 N hN m ν hν t htt hIR
  have hJ0 := h4 N hN m ν hν t htt hIR
  have hRf := (hRef b hb ho).1 (b * N) hbN m ν hν t ht1
  have hRc (p : ℝ) (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) := (hRef b hb ho).1 N hN (m + 1) p hp t' ht'
  have hTf := hTot b hb ho (b * N) hbN m ν hν t ht1 hIR
  have hTc (p : ℝ) (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) := hTot b hb ho N hN (m + 1) p hp t' ht' hIR'
  have hh : gm * U0 ≤ 1 := by
    have hh := (lt_div_iff₀ (show 0 < 2 * U0 by positivity)).1 (show g < 1 / (2 * U0) from hg)
    nlinarith only [hh, mul_le_mul_of_nonneg_right hgmb hU0.le]
  have hsmall {c : ℝ} (h : c ≤ U0) : c * gm ≤ 1 :=
    (mul_le_mul_of_nonneg_right h hgm.le).trans (mul_comm gm U0 ▸ hh)
  have hUs (i : Fin 10) : us i * gm ≤ 1 := hsmall (hus' i)
  have hgmHalf : 2 * gm ≤ 1 := hUs 0
  have hgm1 : gm ≤ 1 := by linarith only [hgmHalf, hgm.le]
  have hKgm : K' * gm ≤ 1 := hUs 1
  refine ⟨h1.1.1, ?_⟩
  intro ν' r' g' hc'
  have hν' := hc'.2.1
  have hNu := h1.2.2.2.2.2.2.2 ν' r' g' hc'
  have hQ4 := h2.2.2.2 ν' r' g' hc'
  have hgStep := h5.2.2 ν' r' g' hc'
  have hμ : interpEnergy b m (b * levelSide Q b M (m + 1)) ν (s.sched m) H 0 =
      refQuad b m (b * levelSide Q b M (m + 1)) ν (s.sched m) := by
    funext z
    simp only [interpEnergy, zero_mul, add_zero]
  have hcV4 : ContDiff ℝ ∞ V₄ := stepCCont_quartic_smooth
  have hV4diff (j : Fin 2) :
      Differentiable ℝ (![V₄, V₄] j) ∧ Differentiable ℝ (fderiv ℝ (![V₄, V₄] j)) := by
    have hd : ContDiff ℝ 1 (fderiv ℝ V₄) := hcV4.fderiv_right (by simp)
    have hh := And.intro (hcV4.differentiable (by simp)) (hd.differentiable (by norm_num))
    fin_cases j <;> exact hh
  have hDV4 (k : ℕ) (hk : k ∈ ({1, 2} : Finset ℕ)) (j : Fin 2) :
      DerivBound ρ' k (![V₄, V₄] j) (Ccum * gm) := by
    fin_cases j <;> exact (h7.2 k hk).2.2.1
  have hW (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    h7.1 2 (by simp) k hk hk8 0 (by simp) ![V₄, V₄] (fun _ => Ccum * gm)
      hV4diff (hDV4 1 (by simp)) (hDV4 2 (by simp))
  simp only [hμ, Fin.prod_univ_two] at hW
  have hsW : ContDiff ℝ 8 W := (hW 2 (by decide) (by decide)).2.1
  have hdW (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :
      DerivBound ρ2 k W (Var * gm^2) := by
    intro z xs
    simpa only [show Ccum * (Ccum * gm * (Ccum * gm)) = Var * gm^2 by dsimp [Var]; ring] using
      (hW k hk hk8).2.2 z xs
  have hInterp := h6.2.2.2
  simp only [hμ] at hInterp
  obtain ⟨hDomGc, hMassW, hQuartW, _, _, _, hVarW, _, _, _, _⟩ := hG
  have hiVar x y := (hDomGc.2.2.2.2.1 x y).2.1
  have hBdiag (x : TorusSite N) : refCov b (m + 1) N ν t' x x ≤ Dr := by
    have hx := (hRc ν hν).2.2.2.2.2.2.2.1 hIR' x x
    exact (le_abs_self _).trans (hx.trans (div_le_self hDr.le <|
      one_le_pow₀ (le_add_of_nonneg_right (sqrt_nonneg _))))
  have hTbSym := stepCCont_massDerivative_symm hRf.2.2.2.2.2.2.2.2.2.1
  have hTcSym := stepCCont_massDerivative_symm (hRc ν hν).2.2.2.2.2.2.2.2.2.1
  have hTdecay (p : ℝ) (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : TorusSite N) :
      |refInvDerivT b (m + 1) N p t' x y| ≤ Dr * exp (-cr * torusDist x y) :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans ((hRc p hp).2.2.2.2.2.1 x y)
  exact @stepCCont_pointwise cm Dm cr Dr ρ κ δ Λ ρ' Rrow b ib Cexp θ Λ' ς ε0 hMove hRows hExp m N inferInstance t t' H
    (fun ε ε' hε hratio hε' hAdm hBase => (h13 ho N hN m ε ε' H hε hratio hε' hAdm hBase).2.1) Cj2late hDm hDr
    hcρ hρ' Cj hCj Cj2 hCj2 hRrow hb hb0 ho C0 hC0 hCexp Cs hCs hθmax' hθ hθhalf hς hε0 Ch hCh Ccum hCcum K
    hK hpK A hA Ca hCa Cq hCq Cca hCca hMc K' hK' hpK' Cn Cqn Cg hCg ν r gm a ha hag hBpos hB1
    htEq hc hrem hgm hr hν hN hbN htpos htm ht' h1.1.2.2.2.2.1 h1.2.1 (h1.2.2.1 4 (by simp))
    (h1.2.2.2.1 5 (by decide) (by decide)) hwin.2.1 h6.2.1.1 hInterp hcV4 hsW hdW (fun k hk => (h7.2 k hk).2.1) (fun k hk =>
    (h7.2 k hk).2.2.2.2) (fun k hk => (h7.2 k hk).2.2.1) hMassW hQuartW hiVar hVarW hStep.1 hStep.2.1
    hStep.2.2.2.2.2.1 hStep.2.2.2.2.2.2 hI0 hJ0 hBdiag (hRc ν hν).1 hTbSym hTcSym hTdecay hTf.2.2.2.1 hTf.2.2.2.2.1
    (fun p hp => (hTc p hp).2.2.2.1) (fun p hp => (hTc p hp).2.2.2.2.1) (hTc ν hν).2.2.2.2.2.2.1 hUs hgmHalf
    hgm1 hKgm ν' r' g' hc' hν' hNu hQ4 hgStep

end Phi44.Proofs
