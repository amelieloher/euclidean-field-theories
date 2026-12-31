module

public import SigmaModel.Proofs.Step.WindowRetained.RegionalCharges
public import SigmaModel.Proofs.Step.WindowRetained.OriginLabels

/-! Absolute charges of the finite first-power labels at one origin,
LowWindowRetainedBound, L2028–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset ExpPolynomialTerms

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice)

@[expose] noncomputable def labelCharge : StepLabel Lattice Lattice → ℝ
  | .term k o R _ => termCharge X k o R
  | _ => 0

theorem labelCharge_nonneg (a : StepLabel Lattice Lattice) : 0 ≤ labelCharge X a := by
  cases a with
  | term k o R j => exact termCharge_nonneg X k o R
  | _ => exact le_rfl

theorem origin_charge_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset Lattice) (o : Lattice) (j : Fin 2) (T : ℝ)
    (hT : 1 ≤ T) (hB : (B.card : ℝ) ≤ T) (hS : ((X.sites B).card : ℝ) ≤ T)
    (hcharge : ∀ p ∈ polyOrders, Summable (charge X.poly p) ∧
      ∑' r, charge X.poly p r ≤ T)
    (L : Finset (StepLabel Lattice Lattice))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ B) :
    ∑ a ∈ L.filter (fun a => ∃ k ∈ ordinaryKinds j, ∃ R, a = .term k o R 0),
      labelCharge X a ≤ 15*T^6 := by
  rw [retained_origin_labels X B o j L hL,
    sum_image (fun a _ b _ h => by
      rcases a with ⟨R,k⟩
      rcases b with ⟨S,l⟩
      cases h
      rfl),sum_product,sum_comm]
  let R := retainedBlockSets X B o
  let S := R.image (fun R => (o,R))
  have hkeys (l : Lattice × Finset Lattice) (hl : l ∈ S) :
      l.1 ∈ B ∧ l.2 ⊆ B := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
    have h := (term_support_iff X B o r .loc).mpr hr
    exact ⟨h (ordinary_origin_mem_supp X .loc o r),(term_blocks_subset X .loc o r 0).trans h⟩
  have hk (k : TermKind) (hk : k ∈ ordinaryKinds j) :
      ∑ r ∈ R, termCharge X k o r ≤ 5*T^6 := by
    have hm := (ordinaryKinds_mem j k).mp hk
    have hk' : k.order = 2 ∨ (k.order = 4 ∧ k ≠ .smooth) := by
      fin_cases j <;> simp_all
    have hh := regional_term_charge X hg hc B S k T hT hk' hkeys hB hS hcharge
    rw [show S = R.image (fun R => (o,R)) from rfl,
      sum_image (fun a _ b _ h => congrArg Prod.snd h)] at hh
    exact hh
  change ∑ k ∈ ordinaryKinds j, ∑ r ∈ R, termCharge X k o r ≤ _
  refine (sum_le_sum hk).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hcard : ((ordinaryKinds j).card : ℝ) ≤ 3 := by
    fin_cases j <;> norm_num [ordinaryKinds]
  calc
    _ ≤ 3*(5*T^6) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end SigmaModel.WindowRetained
