module

public import Phi44.Statements.S12.AveragedGradients
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.SecondDerivativeLocality
public import Phi44.Proofs.S12.Average.RowDecay
import Phi44.Proofs.S12.Average.IncrementRows
import Phi44.Proofs.S12.Average.RowSum
import Phi44.Proofs.S12.Average.SetupBounds
import Phi44.Proofs.S12.Average.SumIncrements
import Phi44.Proofs.S1314.Cubic.ChainContraction
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Proposition 12.7

The scalar estimates for each row and response increment combine in
the field norm. At zero momentum the row sizes have the extra
inverse-square side factor. Summing the increments gives the two
claims of paper lines 4222 and 4227.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

open Average

private theorem unit_spinsTo_norm (Ch : ObservationChain) (n : ℕ) (hn : n ≤ Ch.M)
    (F : TorusField (Ch.side 0) → ℂ) :
    cubicFieldNorm (Ch.extLaw (n + 1)) (Ch.spinsToField n hn fun φ (_ : Unit) => F φ) =
      cubicNorm (Ch.extLaw (n + 1)) (Ch.spinsTo n hn F) := by
  simp only [cubicFieldNorm, cubicNorm, sqNormField, sqNorm, ObservationChain.spinsToField, Fintype.sum_unique]

private theorem finish_conditioned_increments (hCons : ChainConsistency.Stmt)
    {D : TunedSetup} {g : ℝ} (hg : 0 < g) (hb : 1 < (D.b : ℝ)) (hκ : 0 < D.kap)
    (T : TunedFlow D g) (M m i n : ℕ) (hi : i ≤ m) (hn : n ≤ M)
    (k : TorusSite (D.side M)) (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ)
    (δ : ℕ → ℝ) (hδ : ∀ j < m, δ j ≤ (D.b : ℝ) ^ D.kap * δ (j + 1)) (hδi : 0 ≤ δ i)
    {C : ℝ} (hC : 0 ≤ C) :
    let Ch := depthChain D.b D.Q M (T.lam M) g
    let μ := Ch.extLaw 0
    let ν := Ch.extLaw (n + 1)
    let v j := scaleIncrement (fun j => G (D.ell j)) (fun _ => waveCoeff k) j
    let rate j := (D.b : ℝ) ^ (-(4 * D.kap * ((n : ℝ) - j)))
    let L := (D.side M : ℝ) ^ 2
    let K := C * (1 - (D.b : ℝ) ^ (-3 * D.kap))⁻¹
    (∀ x, MemLp (fun φ => G (D.ell i) φ x - waveCoeff k x) 2 μ) →
    (∀ j ≤ i, ∀ x, MemLp (fun φ => v j φ x) 2 μ) →
    (∀ j ≤ i, cubicFieldNorm ν (Ch.spinsToField n hn (v j)) ≤ C * (δ j * rate j)) →
    (k = 0 → ∀ j ≤ i, ∀ x, cubicNorm ν (Ch.spinsTo n hn fun φ => v j φ x) ≤ C * (δ j * rate j) / L) →
    sqNormField ν (Ch.spinsToField n hn fun φ x => G (D.ell i) φ x - waveCoeff k x) ≤
      ENNReal.ofReal ((K * δ i * rate i) ^ 2) ∧
    (k = 0 → ∀ x, sqNorm ν (Ch.spinsTo n hn fun φ => G (D.ell i) φ x - waveCoeff k x) ≤
      ENNReal.ofReal ((K * δ i * rate i / L) ^ 2)) := by
  intro Ch μ ν v rate L K hG hv hrate hsite
  have hp (x : TorusSite (D.side M)) :
      MemLp (Ch.spinsTo n hn fun φ => G (D.ell i) φ x - waveCoeff k x) 2 ν :=
    (cubic_spinsTo_contraction hCons D.b D.Q M (T.lam M) g hg n hn _ (hG x)).1
  have h := conditioned_increment_sum_le hCons hg hb hκ m i n hi hn (fun j => G (D.ell j))
    (fun _ => waveCoeff k) δ hδ hδi C hC hv hrate
  have hnF : cubicFieldNorm ν (Ch.spinsToField n hn fun φ x => G (D.ell i) φ x - waveCoeff k x) ≤
      K * δ i * rate i := by
    rw [mul_assoc]
    exact h
  refine ⟨sqNormField_le_of_cubic_norm hp hnF, fun hk x => sqNorm_le_of_cubic_norm (hp x) ?_⟩
  have hL : 0 ≤ L := sq_nonneg _
  let W (j : ℕ) (φ : TorusField (D.side M)) (_ : Unit) := G (D.ell j) φ x
  let X (_ : TorusField (D.side M)) (_ : Unit) := waveCoeff k x
  have hv' (j : ℕ) (hj : j ≤ i) (_ : Unit) :
      MemLp (fun φ => scaleIncrement W X j φ ()) 2 μ := by
    cases j <;> exact hv _ hj x
  have hr' (j : ℕ) (hj : j ≤ i) :
      cubicFieldNorm ν (Ch.spinsToField n hn (scaleIncrement W X j)) ≤ (C / L) * (δ j * rate j) := by
    have he : scaleIncrement W X j = (fun φ (_ : Unit) => v j φ x) := by
      cases j <;> rfl
    calc
      _ = cubicFieldNorm ν (Ch.spinsToField n hn fun φ (_ : Unit) => v j φ x) :=
        congrArg (fun F => cubicFieldNorm ν (Ch.spinsToField n (show n ≤ Ch.M from hn) F)) he
      _ = cubicNorm ν (Ch.spinsTo n hn fun φ => v j φ x) :=
        unit_spinsTo_norm Ch n (show n ≤ Ch.M from hn) (fun φ => v j φ x)
      _ ≤ C * (δ j * rate j) / L := hsite hk j hj x
      _ = _ := by ring
  have hh := conditioned_increment_sum_le hCons hg hb hκ m i n hi hn W X δ hδ hδi
    (C / L) (div_nonneg hC hL) hv' hr'
  change cubicFieldNorm ν (Ch.spinsToField n hn
    (fun φ (_ : Unit) => G (D.ell i) φ x - waveCoeff k x)) ≤ _ at hh
  have he := unit_spinsTo_norm Ch n (show n ≤ Ch.M from hn) (fun φ => G (D.ell i) φ x - waveCoeff k x)
  exact he.symm.le.trans (hh.trans_eq (by dsimp only [K]; ring))

/-- The averaged gradients and the zero-momentum site bound of Proposition 12.7. -/
public theorem averagedGradients_of (h1 : Phi44.ResponseComparison.Stmt) (h2 : Phi44.ResponseIdentities.Stmt)
    (h3 : Phi44.SecondDerivativeLocality.Stmt) (h4 : Phi44.ConditionalChainRule.Stmt)
    (h5 : Phi44.TransferOfGradients.Stmt) (h6 : Phi44.ConditionalLinkBounds.Stmt)
    (h7 : Phi44.TransferBounds.Stmt) (h8 : Phi44.BrascampLieb.Stmt) (h9 : Phi44.BoundsAtEveryField.Stmt)
    (h10 : Phi44.SchurTest.Stmt) (h11 : Phi44.TunedMass.Stmt) (_h12 : Phi44.LiftLaw.Stmt)
    (h13 : Phi44.TransferMatrix.OneSitePotential.Stmt) (h14 : Phi44.SpinPotential.Regular.Stmt)
    (h15 : Phi44.MixtureCoercivity.Stmt) (h16 : Phi44.ChainDomination.Stmt) (h17 : Phi44.ChainConsistency.Stmt)
    (h18 : Phi44.FlowDomain.Stmt) (h19 : Phi44.TransferMatrix.ExistsUnique.Stmt) :
    Phi44.AveragedGradients.Stmt := by
  let AND := @MobilityAux.tunedEventually_and
  refine MobilityAux.tunedEventually_mono ?_ (AND averaged_setup_bounds
    (AND (scale_increment_size h1 h2 h18) (AND (increment_weighted_hessian h3 h1 h2 h18)
      (tuned_row_decay h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h15 h16 h17 h18 h19))))
  intro D ⟨⟨hκ, hb3, _, hgpos⟩, ⟨B, hB, hSize⟩, ⟨C, hC, hHess⟩, ⟨E, hE, hDecay⟩⟩
  let S := Real.sqrt (3 * (B ^ 2 + C ^ 2 + 1))
  let K := E * S
  let J := (1 - (D.b : ℝ) ^ (-3 * D.kap))⁻¹
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b from lt_of_lt_of_le (by decide : 1 < 3) hb3)
  have hJ : 0 < J := inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)))
  have hK : 0 < K := mul_pos hE (Real.sqrt_pos.2 (by positivity))
  refine ⟨K * J, mul_pos hK hJ, ?_⟩
  filter_upwards [hgpos, hSize, hHess, hDecay] with g hgpos hSize hHess hDecay
  intro T M hM k A Z G hF m δ hδ i hi n hin hn Ch rate
  have hg := hgpos.1
  let μ := Ch.extLaw 0
  let ν := Ch.extLaw (n + 1)
  let v j := scaleIncrement (fun j => G (D.ell j)) (fun _ => waveCoeff k) j
  let r j := (D.b : ℝ) ^ (-(4 * D.kap * ((n : ℝ) - j)))
  let L := (D.side M : ℝ) ^ 2
  have hProb : IsProbabilityMeasure μ := (h18 D.b D.Q M (T.lam M) g hg).1.isProbabilityMeasure
  let : IsFiniteMeasure μ := ⟨lt_of_eq_of_lt hProb.measure_univ ENNReal.one_lt_top⟩
  have hG (x : TorusSite (D.side M)) : MemLp (fun φ => G (D.ell i) φ x - waveCoeff k x) 2 μ := by
    have hm : MemLp (fun _ : TorusField (D.side M) => waveCoeff k x) 2 μ := memLp_const (μ := μ) _
    exact ((hF _ (pow_pos (Nat.cast_pos.mpr D.b_pos) i)).2.1.2.1 x).sub hm
  have hjoint (j : ℕ) (hj : j ≤ i) :
      (∀ x, MemLp (fun φ => v j φ x) 2 μ) ∧
      cubicFieldNorm ν (Ch.spinsToField n hn (v j)) ≤ K * (δ j * r j) ∧
      (k = 0 → ∀ x, cubicNorm ν (Ch.spinsTo n hn fun φ => v j φ x) ≤ K * (δ j * r j) / L) := by
    have hjm : j ≤ m := hj.trans hi
    have hjM : j ≤ M := hj.trans (hin.trans hn)
    have hδj : 0 < δ j := (hδ.2.1 j hjm).1
    obtain ⟨U, hU, hUsize⟩ := hHess hg T M hM k A Z G hF m δ hδ j hjm
    obtain ⟨a, hrow, hsum, hsite⟩ := increment_row_amplitudes h18 hg T M k A Z G hF j hδj hB.le hC.le
      (hSize hg T M hM k A Z G hF m δ hδ j hjm).1 U hU hUsize
    have hRow (x : TorusSite (D.side M)) :
        cubicNorm ν (Ch.spinsTo n hn fun φ => v j φ x) ≤ E * (a x * r j) := by
      let Ux : rowSpace Ch 0 := ⟨fun φ y => U φ x y, (hU x).2.1⟩
      obtain ⟨ha, hm, hs, hw⟩ := hrow x
      exact hDecay hg T M hM j hjM x (fun φ => v j φ x) Ux (hU x) hm (a x) ha hs
        (hw Ux (fun _ _ => rfl)) n (hj.trans hin) hn
    refine ⟨fun x => (hU x).1, ?_, ?_⟩
    · have hLp (x : TorusSite (D.side M)) :
          MemLp (Ch.spinsTo n hn fun φ => v j φ x) 2 ν :=
        (cubic_spinsTo_contraction h17 D.b D.Q M (T.lam M) g hg n hn _ (hU x).1).1
      have hh := field_norm_from_rows (F := Ch.spinsToField n hn (v j)) hLp
        (mul_nonneg hE.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg (Real.sqrt_nonneg _) hδj.le)
        (fun x => (hRow x).trans_eq (by ring)) hsum
      exact hh.trans_eq (by dsimp only [K, S]; ring)
    · intro hk x
      have hr : 0 ≤ r j := Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact (hRow x).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsite hk x) hr) hE.le).trans_eq
        (by dsimp only [K, S, L]; ring))
  exact finish_conditioned_increments h17 hg hb hκ T M m i n hi hn k G δ
    (fun j hj => (hδ.2.2.2 j hj).1) (hδ.2.1 i hi).1.le hK.le hG
    (fun j hj => (hjoint j hj).1) (fun j hj => (hjoint j hj).2.1)
    (fun hk j hj => (hjoint j hj).2.2 hk)

end Phi44.Proofs
