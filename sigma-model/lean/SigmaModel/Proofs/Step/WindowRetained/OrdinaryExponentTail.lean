module

public import SigmaModel.Proofs.Step.WindowRetained.TermScale
public import SigmaModel.Proofs.Step.WindowRetained.TrimmedFieldPower
public import SigmaModel.Proofs.Step.WindowRetained.LocalExponentPower
public import SigmaModel.Proofs.Step.WindowRetained.MatrixExponentBudget
public import SigmaModel.Proofs.Step.WindowRetained.PolyExponentBudget
public import SigmaModel.Proofs.Step.WindowRetained.ExponentPower
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Every retained ordinary exponent on the active trimmed sample has a common
polynomial derivative envelope times its spatial charge, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore ExpPolynomialTerms

/-- Uniform scalar factor in the polynomial derivative bound. -/
theorem ordinary_exponent_tail (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice)
      (V : D → Config Lattice n) (a : D) (Z : X.free B ∅ × Fin n → ℝ)
      (T t : ℝ) (k : TermKind) (o : Lattice) (R : Finset Lattice),
      X.T = Periods.plane → X.g.IsLawful → X.T.IsCoarse X.g X.T' →
      (false,false,false) ∈ X.sym → C ≤ T → R ⊆ B →
      PhysicalTermScale X B T → CutoffPathScale X T t →
      FieldPathBudget X B V a Z T → TrimmedFieldBudget X B P V a Z T →
      (k.order = 2 ∨ (k.order = 4 ∧ k ≠ .smooth)) →
      LiftFlatScore.JetAt 8 (fun z => X.expo ⟨B,∅,V z,trimmedSample X B P (V z) Z⟩ k o R)
        a (T^100000 * termCharge X k o R) := by
  obtain ⟨C,hC,hmask⟩ := graphMask_path_jet
  refine ⟨C,hC,?_⟩
  intro D _ _ X B P V a Z T t k o R hTplane hg hc hsym hCT hR hs hcut hfield htrim hk
  let q := fun z => trimmedSample X B P (V z) Z
  have hT : 1 ≤ T := by linarith [hs.large]
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hloc : LiftFlatScore.JetAt 8 (fun z => X.expo ⟨B,∅,V z,q z⟩ .loc o R) a
      (T^100000 * termCharge X .loc o R) := by
    by_cases hR' : R = ∅
    · simp only [StepOn.expo,termCharge,ite_eq_left hR',mul_one]
      have H := local_exponent_majorant X B V q a T (T^10207) hs.large (by positivity)
        hs.fine_card hs.block_card hs.coarse_card hs.plaquette_card hs.free_card
        (by rw [abs_of_nonneg (zero_le_one.trans hs.strength)]; exact hs.strength_le)
        (fine_weight_abs X) (coarse_weight_abs X) (corner_weight_abs X) htrim.localInputs o
      exact H.mono (local_budget_power hs.large)
    · simp only [StepOn.expo,termCharge,ite_eq_right hR',mul_zero]
      simpa using (LiftFlatScore.JetAt.const 8 (0:ℝ) a)
  have hmat (j : Fin 2) :
      LiftFlatScore.JetAt 8 (fun z => X.expo ⟨B,∅,V z,q z⟩ (.mat j.castSucc) o R) a
        (T^100000 * termCharge X (.mat j.castSucc) o R) := by
    have hparent (x : Lattice) (hx : x ∈ X.free B ∅) :
        LiftFlatScore.JetAt 8 (fun z => (X.parent (V z) x : Amb n)) a (T^1802) :=
      (hfield.parent x (Finset.mem_filter.mp hx).1).mono
        (le_self_pow₀ hT (by decide))
    have hmean (x : Lattice) (_hx : x ∈ X.free B ∅) :
        LiftFlatScore.JetAt 8 (fun z => X.mu ⟨B,∅,V z,q z⟩ x) a (T^1802) :=
      (htrim.mean x).mono (pow_le_pow_right₀ hT (by decide))
    have H := matrix_exp_budget X B V q a hg hc j o R T (T^1802) hT (one_le_pow₀ hT)
      hs.precision hs.covariance_all hs.precision_range hs.covariance_range
      (Tools.dist_symm X.T) hparent htrim.tangent hmean
    simp only [StepOn.expo,termCharge,Fin.val_castSucc]
    apply H.mono
    have hb : |X.b| ≤ T := by
      rw [abs_of_nonneg (zero_le_one.trans hs.strength)]
      exact hs.strength_le
    apply mul_le_mul_of_nonneg_right (matrix_budget_power hs.large hb)
    exact add_nonneg (ExpMatrixTerms.walkCount_nonneg X _ _ _)
      (ExpMatrixTerms.walkCount_nonneg X _ _ _)
  have hpoly (j : Fin 2) :
      LiftFlatScore.JetAt 8 (fun z => X.expo ⟨B,∅,V z,q z⟩ (.poly j) o R) a
        (T^100000 * termCharge X (.poly j) o R) := by
    let M := ((1+((X.edges B).card:ℝ))*(C*t⁻¹^8*(T^600)^16))^8
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have H := poly_exp_budget X B V q a hTplane hg hc hsym R hR o (j.val+1) (T^600) M
      (one_le_pow₀ hT) hM hs.strength (fun p hp => (hs.charge p hp).1) htrim.spin
      (fun p x r hr => regional_graph_mask X B V q a C
        (fun E R t => hmask X B V q a E R t) hC (T^600) t (one_le_pow₀ hT)
        hcut.pos hcut.one hcut.graph htrim.spin _ ((polynomial_graph_sites X hg hc r x R
          (le_of_eq hr)).trans (ExpMarginals.sites_mono X hR)))
    have hM' : M ≤ T^76888 :=
      graph_mask_power hs.large hC hCT hcut.pos hcut.inv (by positivity) hs.fine_card
    simp only [StepOn.expo,termCharge]
    apply H.mono
    apply mul_le_mul_of_nonneg_right (poly_budget_power hs.large hs.strength
      hs.strength_le hM hM')
    exact Finset.sum_nonneg (fun p _ => grouped_nonneg X p (o,R))
  rcases hk with hk | hk
  · rw [order_two_kind_iff] at hk
    rcases hk with rfl | rfl | rfl
    · exact hloc
    · exact hmat 0
    · exact hpoly 0
  · rw [order_four_kind_iff] at hk
    rcases hk with rfl | rfl
    · exact hmat 1
    · exact hpoly 1

end SigmaModel.WindowRetained
