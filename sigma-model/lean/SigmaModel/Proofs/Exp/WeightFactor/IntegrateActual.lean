module

public import SigmaModel.Proofs.Exp.WeightFactor.AllOrders
public import SigmaModel.Proofs.Exp.WeightFactor.PairLocalTests
public import SigmaModel.Proofs.Exp.WeightFactor.MixedWeight
import SigmaModel.Proofs.Exp.IntegralBase.SelectionJet
import SigmaModel.Proofs.Exp.IntegralBase.MarginalMoment

/-! # The factor modulus passes through the common law and the auxiliary draws (L7080–L7092). -/

public section

namespace SigmaModel.WeightFactor.PairFactors

open Classical MeasureTheory Filter IntegralBase
open scoped Matrix Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {p : PairParameters n G G'} {C : Finset (StepLabel G G')} {D Dw : ℝ}
    (b : PairFactors p C D Dw 𝕜)

local notation "B" => b.Y.selections.support C
local notation "m" => StepOn.patternOf C
local notation "E" => b.Y.selections.graph b.Y.T' C
local notation "choices" => (b.Y.drawn B m → Option b.Y.g.block)
local notation "f" => (fun V => b.X.weightWith b.Y C V-b.Y.selections.weight C V)

/-- All choices use the same small derivative majorant on the unmarked-output graph. -/
theorem integratedJet (hn : 0 < n) (h : p.Angles) (hnom : ¬hasOutput p.marks)
    {Cd M ε : ℝ} (hCd : 0 ≤ Cd) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hbig : 0 ≤ b.Y.big)
    {md : ℕ} (hLaw : LawTransfer b.Y C 8 md Cd)
    (hX : b.X.WeightWithIntegrable b.Y C) (hY : b.Y.WeightWithIntegrable b.Y C)
    (houtX : ∀ σ : choices, ∀ q,
      DependsOn (fun V => b.X.integrand B C V (b.Y.choice B m σ) q) (B : Set G'))
    (houtY : ∀ σ : choices, ∀ q,
      DependsOn (fun V => b.Y.integrand B C V (b.Y.choice B m σ) q) (B : Set G'))
    (hMoment : ∀ V, Integrable (fun Z => (1+noiseSize b.Y C V Z)^md) (b.Y.noise n B m) ∧
      ∫ Z, (1+noiseSize b.Y C V Z)^md ∂b.Y.noise n B m ≤ M)
    (hPoint : ∀ (V : Config G' n) (q : Config G n) (choice : G' → Option Lattice),
      b.Y.GoodOutput C V → (∀ y k, choice y = some k → k ∈ b.Y.g.block) →
      ∀ j ≤ 8, ∀ A : Fin j → G' → Skew n, UnitDirections b.Y A →
      let s : StepState n G G' := ⟨B,m,V,q⟩
      let t := fun z =>
        {s with V := rotateSpins A z V, q := b.Y.moveInput (heldSites b.Y s C) A z q}
      LiftFlatScore.JetAt j (fun z => b.X.integrand B C (t z).V choice (t z).q -
        b.Y.integrand B C (t z).V choice (t z).q) 0 ε)
    (base : Config G' n) (hbase : ∀ e ∈ E, ‖b.Y.T'.diff base e‖ < 4*b.Y.u') :
    JetAt 8 b.Y.u' f base ((Fintype.card choices : ℝ) *
      (Cd*(b.Y.big+(readSites b.Y B C).card)^md*M*ε)) := by
  have hu : 0 < b.Y.u' := b.angleY.symm ▸ h.w
  obtain ⟨a,c,ha,hac,hc,hbase'⟩ := choose_guard b.Y.T' E base b.Y.u' hu hbase
  let Good := fun V : Config G' n => ∀ e ∈ E, ‖b.Y.T'.diff V e‖^2 < a
  have hgood (V : Config G' n) (hV : Good V) : b.Y.GoodOutput C V :=
    b.Y.goodOutput_of_shortGraph (fun e he =>
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ((hV e he).trans (hac.trans hc)))
  have hdraw (σ : choices) : JetAt 8 b.Y.u'
      (fun V => ∫ η, integrateTest b.Y C
        (mixedTest (X := b.X) (Y := b.Y) C base (b.Y.choice B m σ) a c) η V
          ∂productUnif (b.Y.fixed B m) n) base
      (Cd*(b.Y.big+(readSites b.Y B C).card)^md*M*ε) := by
    let choice := b.Y.choice B m σ
    have hchoice := choice_mem b.Y C σ
    have hchoiceX : ∀ y k, choice y = some k → k ∈ b.X.g.block := by
      have hg : b.Y.g = b.X.g := by rw [b.common.same]
      intro y k hk
      rw [← hg]
      exact hchoice y k hk
    have htest := b.mixedTests h base choice hac (ha.trans hac) (by rwa [← b.angleY]) hnom
      (choice_mem b.Y C σ)
    have hlocX (V : Config G' n) :
        DependsOn (b.X.integrand (b.X.selections.support C) C V choice)
          ((readSites b.X (b.X.selections.support C) C ∪
            b.X.fixed (b.X.selections.support C) m : Finset G) : Set G) := by
      simpa only [b.regionX,b.marks] using b.inputLocalX choice hchoiceX V
    have hlocY (V : Config G' n) : DependsOn (b.Y.integrand B C V choice)
        ((readSites b.Y B C ∪ b.Y.fixed B m : Finset G) : Set G) := by
      simpa only [b.region,b.marks] using b.inputLocalY choice (choice_mem b.Y C σ) V
    have hside : b.Y.g.side ≤ b.Y.M := by
      exact_mod_cast (show (b.Y.g.side:ℝ) ≤ b.Y.M from by
        linarith [b.boundsY.size,Nat.cast_nonneg (α := ℝ) (cutRange b.Y.M)])
    apply common_outer_jet b.Y C hCd hbig hM hε hn hu b.boundsY.grid b.boundsY.coarse
      hLaw _ htest base Good
    · exact fun j A => graph_short_germ b.Y.T' E base A a hbase'
    · intro V hV
      exact readSite_good b.Y b.boundsY.grid b.boundsY.coarse hside C V (hgood V hV)
    · intro V hV q j hj A hA
      let W := freezeConfig B base V
      let A' := freezeDirections B A
      have he := mixed_pull_short b.common C base choice a c A V q hac hV
        b.boundsY.grid b.boundsY.coarse hlocX hlocY
      rw [((he.iteratedFDeriv ℝ j).eq_of_nhds)]
      have hv' := freeze_good b.Y C base V (hgood V hV)
      have ha' := freeze_unit B A hu.le hA
      have H := hPoint W q choice hv' (choice_mem b.Y C σ) j hj A' ha'
      have hh := H.norm_le j le_rfl
      apply (ContinuousMultilinearMap.le_opNorm _ _).trans
      exact (mul_le_of_le_one_right (norm_nonneg _) (by simp [Pi.norm_single])).trans hh
    · exact fun V _ => (hMoment V).1
    · exact fun V _ => (hMoment V).2
  exact mixed_from_tests C hn b.common base hac hc hu hbase' 8 hX hY houtX houtY hdraw

end SigmaModel.WeightFactor.PairFactors

