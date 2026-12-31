module

public import SigmaModel.Proofs.Exp.WeightFactor.WalkFamilyJets
public import SigmaModel.Proofs.Exp.WeightFactor.WalkSums

/-! # Inclusion and exclusion preserves the uniform matrix exponent jets (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.WalkFamily

open Classical

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')} {P₀ : Finset G'}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ}

local notation "P" => WalkFamily X₀ B m P₀ j K w u Kc Ag
local notation "tol" => (ChartPair.t ∘ RegularChart.toChartPair ∘ WalkFamily.chart : P → ℝ)
local notation "E" => (Fin j → ℝ)

/-- The inclusion-exclusion process is a finite linear combination of fixed-site jets. -/
theorem sum_pair (o : G')
    {f g : (R : P₀.powerset) → (X₀.free B m ∩ X₀.sites R : Finset G) → P → E → ℝ}
    (h : ∀ R x, UniformJets r tol (f R x) (g R x)) :
    UniformJets r tol
      (fun p z => ∑ R : P₀.powerset, (-1)^(P₀ \ R.1).card *
        ∑ x : (X₀.free B m ∩ X₀.sites R : Finset G),
          if X₀.T.blockOf X₀.g X₀.T' x = o then f R x p z else 0)
      (fun p z => ∑ R : P₀.powerset, (-1)^(P₀ \ R.1).card *
        ∑ x : (X₀.free B m ∩ X₀.sites R : Finset G),
          if X₀.T.blockOf X₀.g X₀.T' x = o then g R x p z else 0) := by
  apply UniformJets.sum Finset.univ
  intro R _
  let a : ℝ := (-1)^(P₀ \ R.1).card
  have ha : UniformJets r tol (fun _ (_ : E) => a) (fun _ _ => a) :=
    UniformJets.of_common (norm_nonneg _) (fun _ => LiftFlatScore.JetAt.const r a 0)
  apply ha.mul
  apply UniformJets.sum Finset.univ
  intro x _
  split_ifs
  · exact h R x
  · exact UniformJets.of_common (B := 0) le_rfl (fun _ => by
      simpa only [norm_zero] using LiftFlatScore.JetAt.const r (0:ℝ) (0:E))

/-- Replace both index sets and row values of a sum over a block, over abstract finsets. -/
private theorem sum_block_congr {α β : Type*} (S S' : Finset α) (h : S = S') (b : α → β)
    (o : β) [∀ a, Decidable (b a = o)] (f : S → ℝ) (g : S' → ℝ)
    (hfg : ∀ x : S', g x = f ⟨x,h.symm ▸ x.property⟩) :
    (∑ x : S, if b x = o then f x else 0) = ∑ x : S', if b x = o then g x else 0 := by
  subst h
  have e : g = f := funext hfg
  rw [e]

/-- The walk sum of a regional chart, read on the retained sets of the reference geometry. -/
private theorem walkSum_row (o : G') (X : StepOn ℝ n G G')
    (h : RegionalAgreement X X₀) (s : StepState n G G')
    (hB : s.B = B) (hm : s.m = m) (f : (R : Finset G') → X.freeIn s R → ℝ)
    (g : (R : P₀.powerset) → (X₀.free B m ∩ X₀.sites R : Finset G) → ℝ)
    (hg : ∀ (R : P₀.powerset) (x : (X₀.free B m ∩ X₀.sites R : Finset G)), g R x =
      f R ⟨x,(h.freeIn s R).symm ▸ (by subst hB hm; exact x.property)⟩) :
    X.walkSum s f o P₀ = ∑ R : P₀.powerset, (-1)^(P₀ \ R.1).card *
      ∑ x : (X₀.free B m ∩ X₀.sites R : Finset G),
        if X₀.T.blockOf X₀.g X₀.T' x = o then g R x else 0 := by
  subst hB hm
  rw [walkSum_fixed X s h]
  refine Finset.sum_congr rfl fun R _ => congrArg _ ?_
  exact sum_block_congr (X₀.freeIn s R) (X₀.free s.B s.m ∩ X₀.sites R)
    (by unfold StepOn.freeIn; rfl) (fun x => X₀.T.blockOf X₀.g X₀.T' x) o
    _ (g R)
    (fun x => (hg R x).trans (congrArg (f R) (Subtype.ext rfl)))

theorem matExp_pair (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (k : Fin 3) (o : G') :
    UniformJets r tol (fun p z => p.chart.X.matExp (p.chart.state z) k o P₀)
      (fun p z => p.chart.Y.matExp (p.chart.state z) k o P₀) := by
  have H := sum_pair (X₀ := X₀) (B := B) (m := m) (P₀ := P₀) (j := j)
    (K := K) (w := w) (u := u) (Kc := Kc) (Ag := Ag) (r := r) o
    (fun R x => matRow_pair (X₀ := X₀) (B := B) (m := m) (j := j) (Ag := Ag)
      hK hu hw hwU hw' hKc hj hr R x k)
  apply H.congr
  · intro p
    apply Filter.Eventually.of_forall
    intro z
    change p.chart.X.matExp (p.chart.state z) k o P₀ = _
    unfold StepOn.matExp
    refine walkSum_row o p.chart.X p.chart.geometry (p.chart.state z) rfl rfl _ _ fun R x => ?_
    exact RegularChart.matRow_eq_of_mem p.chart R x z k _
  · intro p
    apply Filter.Eventually.of_forall
    intro z
    change p.chart.Y.matExp (p.chart.state z) k o P₀ = _
    unfold StepOn.matExp
    refine walkSum_row o p.chart.Y p.chart.toChartPair.geometry' (p.chart.state z)
      rfl rfl _ _ fun R x => ?_
    exact RegularChart.matRow'_eq_of_mem p.chart R x z k _

theorem resExp_pair (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (o : G') :
    UniformJets r tol (fun p z => p.chart.X.resExp (p.chart.state z) o P₀)
      (fun p z => p.chart.Y.resExp (p.chart.state z) o P₀) := by
  have H := sum_pair (X₀ := X₀) (B := B) (m := m) (P₀ := P₀) (j := j)
    (K := K) (w := w) (u := u) (Kc := Kc) (Ag := Ag) (r := r) o
    (fun R x => resRow_pair (X₀ := X₀) (B := B) (m := m) (j := j) (Ag := Ag)
      hK hu hw hwU hw' hKc hj hr R x)
  apply H.congr
  · intro p
    apply Filter.Eventually.of_forall
    intro z
    change p.chart.X.resExp (p.chart.state z) o P₀ = _
    unfold StepOn.resExp
    refine walkSum_row o p.chart.X p.chart.geometry (p.chart.state z) rfl rfl _ _ fun R x => ?_
    exact RegularChart.resRow_eq_of_mem p.chart R x z _
  · intro p
    apply Filter.Eventually.of_forall
    intro z
    change p.chart.Y.resExp (p.chart.state z) o P₀ = _
    unfold StepOn.resExp
    refine walkSum_row o p.chart.Y p.chart.toChartPair.geometry' (p.chart.state z)
      rfl rfl _ _ fun R x => ?_
    exact RegularChart.resRow'_eq_of_mem p.chart R x z _

end SigmaModel.WeightFactor.WalkFamily



