module

public import SigmaModel.Proofs.Exp.ResidualTerms.StateSmooth
public import SigmaModel.Proofs.Exp.ResidualTerms.StateSupport
public import SigmaModel.Proofs.Exp.ResidualTerms.ResidualReadout
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Loads.LoadSize

/-!
# Reading the residual value and mixed derivatives at a label (L1625–L1628)

The full-support coefficient contributes the geometric price of the raw block
set. The root can be any free fine site in its designated block.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical Bg
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {X : StepOn 𝕜 n G G'} (s : StepState n G G') (m : ℕ) (K : ℝ)
  (h : Inputs X m K) (hc : X.T.IsCoarse X.g X.T') (P : Finset G')

include h hc in
theorem root_card_le (o : G') (hM : 100 * X.g.side ≤ X.M) (hp : 0 ≤ X.p) :
    ((Finset.univ.filter (fun x : X.freeIn s P => X.T.blockOf X.g X.T' x = o)).card : ℝ)
      ≤ 25 * X.big ^ 2 := by
  let S := Finset.univ.filter (fun x : X.freeIn s P => X.T.blockOf X.g X.T' x = o)
  have hsub : S.image Subtype.val ⊆ X.sites {o} := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have he := (Finset.mem_filter.mp hi).2
    unfold StepOn.sites
    exact (mem_sitesOf_iff X.g h.grid X.T X.T' hc _ _).mpr (by simp [he])
  have hcard : S.card ≤ X.g.block.card := by
    rw [← Finset.card_image_of_injective S Subtype.val_injective]
    exact (Finset.card_le_card hsub).trans (by
      simp only [StepOn.sites, sitesOf, Finset.singleton_biUnion]
      exact Finset.card_image_le)
  have hbox := ObsEnergy.block_card_le h.grid
  rw [Fintype.card_coe] at hbox
  have he : (ObsEnergy.blockBox X.g.side).card = (2 * (2 * X.g.side) + 1) ^ 2 := by
    simpa [ObsEnergy.blockBox] using ObsLoads.card_lattice_box (2 * X.g.side)
  have hside : (X.g.side : ℝ) ≤ X.M := by exact_mod_cast (by omega : X.g.side ≤ X.M)
  have hbig : (X.M : ℝ) + 1 ≤ X.big := by unfold StepData.big; linarith
  calc
    _ ≤ (25 * ((X.M : ℝ) + 1) ^ 2) := by
      have hh := hcard.trans (hbox.trans_eq he)
      have hcast : (S.card : ℝ) ≤ (2 * (2 * (X.g.side : ℝ)) + 1) ^ 2 := by
        exact_mod_cast hh
      refine hcast.trans ?_
      calc
        _ ≤ (5 * ((X.M : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbig _) (by norm_num)

/-- The real envelope at a single root and raw visited set. -/
@[expose] noncomputable def labelBudget (q : ℝ) : ℝ :=
  40320 * (25 * X.big ^ 2) * stateBudget n X.b (q ^ 2 * K)
    (q ^ 2 * K * Real.exp (-(X.M : ℝ) / K))

include h hc in
theorem label_real_jet (q : ℝ) (hq : 1 ≤ q) (hK : 1 ≤ K) (hbig : 1 ≤ X.big)
    (hu : 0 < X.u) (hu' : X.u ≤ X.u') (hu'' : X.u' ≤ 2 * X.u)
    (hsmallU : 162 * X.u ≤ 1) (hsmallμ : (9 : ℝ) ^ 9 * K * X.big ^ m * X.u ≤ 5)
    (hμ₀ : K * X.big ^ m * X.u ≤ 1)
    (hM : 100 * X.g.side ≤ X.M) (hp : 0 ≤ X.p)
    (hreg : wide X.g X.T' X.M 1 P ⊆ s.B) (hgood : X.IsGood s (wide X.g X.T' X.M 1 P))
    (he' : q ^ 2 * K * Real.exp (-(X.M : ℝ) / K) < 1)
    (hres : let B := q ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      e * B / (1 - e) ≤ B)
    (hsmall : let B := q ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      B * (650 * B * X.big ^ m * X.u + 16 * (e * B / (1 - e))) ≤ 1 / 8)
    (r : ℕ) (hr : r ≤ 8) (o : G') :
    JetAt r X.u' (fun V => X.resExp {s with V := V} o P) s.V
      (labelBudget (X := X) K q * q⁻¹ ^ P.card) := by
  let B := stateBudget n X.b (q ^ 2 * K) (q ^ 2 * K * Real.exp (-(X.M : ℝ) / K))
  let S := Finset.univ.filter (fun x : X.freeIn s P => X.T.blockOf X.g X.T' x = o)
  have hEq (V : Config G' n) :
      X.resExp {s with V := V} o P = coefficient (fun R : Finset P =>
        ∑ x ∈ S, fullResidual X s h.grid hc P V R x) Finset.univ := by
    rw [residual_coefficient X s h.grid hc P V o (fun R => h.unit s (R.image Subtype.val))]
    simp only [S, Finset.sum_filter]
  constructor
  · intro j A
    let f (z : Fin j → ℝ) (R : Finset P) := ∑ x ∈ S,
      fullResidual X s h.grid hc P (rotateSpins A z s.V) R x
    simp_rw [hEq]
    apply coeff_smooth r 0 f
    intro R
    exact ContDiffAt.sum fun x _ =>
      state_smooth s m K h hc P q hq hK hbig hu hsmallU hμ₀ hreg hgood
        r j hr A he' hres hsmall x R
  · intro j hj A hA
    have hj' : j ≤ 8 := hj.trans hr
    let f (z : Fin j → ℝ) (R : Finset P) := ∑ x ∈ S,
      fullResidual X s h.grid hc P (rotateSpins A z s.V) R x
    have hS (x : X.freeIn s P) := state_estimate s m K h hc P q hq hK hbig hu hu' hu''
      hsmallU hsmallμ hreg hgood r j hr hj' A hA he' hres hsmall x
    have hMass : jetMass q r 0 f ≤ S.card * B :=
      starting_site_sum (zero_le_one.trans hq) S _ (fun x _ => (hS x).1)
        (fun x _ => (hS x).2.1)
    have hcoeff := coefficient_jet_le q (zero_lt_one.trans_le hq) r 0 f Finset.univ _ hMass
    have hB : 0 ≤ B := by
      have hb : 0 ≤ stateBudget n X.b (q ^ 2 * K)
          (q ^ 2 * K * Real.exp (-(X.M : ℝ) / K)) := by
        have hden : 0 < 1 - q ^ 2 * K * Real.exp (-(X.M : ℝ) / K) := by linarith
        unfold stateBudget
        positivity
      exact hb
    simp only [hEq]
    refine ((iteratedFDeriv ℝ j (fun z => coefficient (f z) Finset.univ) 0).le_opNorm _).trans ?_
    have hprod : (∏ k : Fin j, ‖(Pi.single k (1 : ℝ) : Fin j → ℝ)‖) ≤ 1 := by
      simp only [Pi.norm_single, norm_one, Finset.prod_const_one, le_refl]
    refine (mul_le_of_le_one_right (norm_nonneg _) hprod).trans ?_
    refine (norm_iteratedFDeriv_le_jetNorm r j hj _ 0).trans ?_
    refine (mul_le_mul_of_nonneg_left hcoeff (by positivity)).trans ?_
    have hfac : (j.factorial : ℝ) ≤ 40320 := by
      exact_mod_cast (show j.factorial ≤ (8 : ℕ).factorial from Nat.factorial_le hj')
    have hcard := root_card_le s m K h hc P o hM hp
    rw [Finset.card_univ, Fintype.card_coe]
    unfold labelBudget
    change (j.factorial : ℝ) * ((S.card : ℝ) * B * q⁻¹ ^ P.card) ≤
      40320 * (25 * X.big ^ 2) * B * q⁻¹ ^ P.card
    calc
      _ ≤ 40320 * ((25 * X.big ^ 2) * B * q⁻¹ ^ P.card) := by
        gcongr
      _ = _ := by ring

end SigmaModel.ResidualWalks
