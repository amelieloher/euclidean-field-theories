module

public import SigmaModel.Proofs.Exp.WeightFactor.IntegrateActual
import SigmaModel.Proofs.Exp.IntegralBase.SelectionJet

/-! # Value and anchored smooth comparison of the mixed selection weights (L7087–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory IntegralBase

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

omit [AddCommGroup G] [AddCommGroup G'] in
theorem noOutput_of_labels {C : Finset (StepLabel G G')} (h : ∀ l ∈ C, l.outs = ∅) :
    ¬hasOutput (StepOn.patternOf C) := by
  rintro ⟨f,hf⟩
  obtain ⟨l,hl,hm⟩ := Finset.mem_biUnion.mp hf
  have he : l = StepLabel.outMark f := by cases l <;> simp_all [StepLabel.marks]
  subst l
  have := h _ hl
  simp [StepLabel.outs] at this

namespace PairParameters

variable (p : PairParameters n G G')

/-- A finite selection admits a common anchor bound independent of the data. -/
@[expose] noncomputable def anchorBound : ℝ :=
  1+∑ o ∈ p.region, ∑ y ∈ p.region, (1+(p.ref.T'.graphDist y o:ℝ))^8

theorem anchor_one : 1 ≤ p.anchorBound := by
  unfold anchorBound
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)

theorem anchor_le (o y : G') (ho : o ∈ p.region) (hy : y ∈ p.region) :
    (1+(p.ref.T'.graphDist y o:ℝ))^8 ≤ p.anchorBound := by
  unfold anchorBound
  have h₁ := Finset.single_le_sum (s := p.region)
    (f := fun x => (1+(p.ref.T'.graphDist x o:ℝ))^8) (fun _ _ => by positivity) hy
  have h₂ := Finset.single_le_sum (s := p.region)
    (f := fun x => ∑ y ∈ p.region, (1+(p.ref.T'.graphDist y x:ℝ))^8)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ho
  exact (h₁.trans h₂).trans (le_add_of_nonneg_left zero_le_one)

@[expose] noncomputable def drawBound : ℝ :=
  (p.ref.g.block.card+1:ℕ)^p.region.card

@[expose] noncomputable def bigBound : ℝ :=
  1+(stepM n p.L p.H p.k : ℝ)+stepP n p.L p.H p.P p.k

end PairParameters

namespace PairFactors

variable {𝕜 : Type} [RCLike 𝕜] {p : PairParameters n G G'} {C : Finset (StepLabel G G')}
    {D Dw : ℝ} (b : PairFactors p C D Dw 𝕜)

local notation "B" => b.Y.selections.support C
local notation "m" => StepOn.patternOf C
local notation "E" => b.Y.selections.graph b.Y.T' C
local notation "choices" => (b.Y.drawn B m → Option b.Y.g.block)
local notation "f" => (fun V => b.X.weightWith b.Y C V-b.Y.selections.weight C V)

theorem draw_le : (Fintype.card choices : ℝ) ≤ p.drawBound := by
  unfold PairParameters.drawBound
  exact_mod_cast (draw_count_bound b.Y B m).trans (by rw [← b.region,b.geomY.grid])

theorem big_eq : b.Y.big = p.bigBound := by
  have hM := b.data.regular'.scaleM.1
  have hP := b.data.regular'.scaleP
  rw [← b.realY] at hM hP
  change b.Y.M = _ at hM
  change b.Y.p = _ at hP
  simp only [StepData.big,PairParameters.bigBound,hM,hP]

theorem read_le : ((readSites b.Y B C).card:ℝ) ≤ p.freeCount := by
  unfold PairParameters.freeCount
  rw [← b.region,← b.geomY.free p.region p.marks,b.marks]
  exact_mod_cast Finset.card_le_card (read_subset_free b.Y p.region C)

theorem selection_modulus (hn : 0 < n) (h : p.Angles) {Cd M ε τ : ℝ}
    (hCd : 0 ≤ Cd) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hbig : 0 ≤ b.Y.big)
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
      ∀ j ≤ 8, (¬hasOutput p.marks ∨ j = 0) →
      ∀ A : Fin j → G' → Skew n, UnitDirections b.Y A →
      let s : StepState n G G' := ⟨B,m,V,q⟩
      let t := fun z =>
        {s with V := rotateSpins A z V, q := b.Y.moveInput (heldSites b.Y s C) A z q}
      LiftFlatScore.JetAt j (fun z => b.X.integrand B C (t z).V choice (t z).q -
        b.Y.integrand B C (t z).V choice (t z).q) 0 ε)
    (hval : p.drawBound*ε ≤ τ)
    (hjet : 8*(p.drawBound*(Cd*(p.bigBound+p.freeCount)^md*M*ε))*p.anchorBound^7 ≤ τ) :
    SelectionDifferenceLe b.X C (b.X.weightWith b.Y C) (b.Y.selections.weight C) τ := by
  have hT : b.X.T' = b.Y.T' := by rw [b.common.same]
  have hu : b.X.u' = b.Y.u' := by rw [b.common.same]
  unfold SelectionDifferenceLe
  rw [b.common.graph,hT,hu]
  change (((∀ l ∈ C, l.outs = ∅) → ∀ o ∈ b.X.selections.support C,
    b.Y.T'.SmoothLe 7 b.Y.u' o E f τ) ∧ ∀ V, ‖f V‖ ≤ τ)
  rw [← b.regionX,b.region]
  refine ⟨?_,?_⟩
  · intro hno o ho
    have hm : ¬hasOutput p.marks := by rw [b.marks]; exact noOutput_of_labels hno
    have hinX (σ : choices) V : DependsOn (b.X.integrand B C V (b.Y.choice B m σ))
        ((readSites b.Y B C ∪ b.Y.fixed B m : Finset G) : Set G) := by
      have hc : ∀ y k, b.Y.choice B m σ y = some k → k ∈ b.X.g.block := by
        have hg : b.Y.g = b.X.g := by rw [b.common.same]
        intro y k hk
        rw [← hg]
        exact choice_mem b.Y C σ y k hk
      simpa only [b.region,b.marks,b.common.readSites,b.common.fixed] using
        b.inputLocalX (b.Y.choice B m σ) hc V
    have hinY (σ : choices) V : DependsOn (b.Y.integrand B C V (b.Y.choice B m σ))
        ((readSites b.Y B C ∪ b.Y.fixed B m : Finset G) : Set G) := by
      simpa only [b.region,b.marks] using b.inputLocalY (b.Y.choice B m σ)
        (choice_mem b.Y C σ) V
    have hLocal := mixed_difference_local C b.boundsY.grid b.boundsY.coarse houtX houtY hinX hinY
    let N := p.drawBound*(Cd*(p.bigBound+p.freeCount)^md*M*ε)
    have hN : 0 ≤ N := by
      have hb := b.big_eq ▸ hbig
      have hf : 0 ≤ p.freeCount := by unfold PairParameters.freeCount; positivity
      have hdraw : 0 ≤ p.drawBound := by unfold PairParameters.drawBound; positivity
      dsimp [N]; positivity
    have hJ (V : Config G' n) (hV : ∀ e ∈ E, ‖b.Y.T'.diff V e‖ < 4*b.Y.u') :
        JetAt 7 b.Y.u' f V N := by
      have H := b.integratedJet hn h hm hCd hM hε hbig hLaw hX hY houtX houtY hMoment
        (fun V q choice hv hc j hj A ha => hPoint V q choice hv hc j hj (Or.inl hm) A ha) V hV
      refine ⟨fun j A => (H.1 j A).of_le (by norm_num),fun j hj A ha => (H.2 j
        (hj.trans (by norm_num)) A ha).trans ?_⟩
      dsimp [N]
      rw [← b.big_eq]
      have hdraw : 0 ≤ p.drawBound := by unfold PairParameters.drawBound; positivity
      gcongr <;> first | exact b.draw_le | exact b.read_le
    have hu' : 0 ≤ b.Y.u' := b.angleY.symm ▸ h.w.le
    have hDist (y : G') (hy : y ∈ B) :
        (1+(b.Y.T'.graphDist y o:ℝ))^8 ≤ p.anchorBound := by
      rw [b.geomY.coarse]
      exact p.anchor_le o y (b.region.symm ▸ ho) (b.region.symm ▸ hy)
    have hA := anchored_bound b.Y.T' b.Y.u' o B E f N p.anchorBound hu' hN p.anchor_one
      hLocal hDist hJ
    refine ⟨fun V hV j A => (hJ V hV).1 j A,?_⟩
    obtain ⟨s,hs,hs'⟩ := hA
    exact ⟨s,hs.trans hjet,hs'⟩
  · intro V
    by_cases hv : b.Y.GoodOutput C V
    · have H := mixed_value_difference b.X b.Y C V hn hε hX hY (fun σ q => ?_)
      · exact H.trans ((mul_le_mul_of_nonneg_right b.draw_le hε).trans hval)
      · let A : Fin 0 → G' → Skew n := fun i => Fin.elim0 i
        have H := hPoint V q (b.Y.choice B m σ) hv (choice_mem b.Y C σ) 0 (by omega)
          (Or.inr rfl) A (fun i => Fin.elim0 i)
        have HH := H.norm_le 0 le_rfl
        simp only [norm_iteratedFDeriv_zero,rotate_zero] at HH
        have hq : b.Y.moveInput (heldSites b.Y ⟨B,m,V,q⟩ C) A 0 q = q := by
          funext x
          simp [StepOn.moveInput,A,rotateSpins,skewRot]
        simp only [hq] at HH
        exact HH
    · change ‖b.X.weightWith b.Y C V - b.Y.selections.weight C V‖ ≤ τ
      rw [mixed_difference_bad C V hv,norm_zero]
      exact (mul_nonneg (by unfold PairParameters.drawBound; positivity) hε).trans hval

end PairFactors
end SigmaModel.WeightFactor

