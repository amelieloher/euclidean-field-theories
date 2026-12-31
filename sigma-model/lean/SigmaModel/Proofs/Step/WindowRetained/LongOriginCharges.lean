module

public import SigmaModel.Proofs.Step.WindowRetained.LongCharges
public import SigmaModel.Proofs.Step.WindowRetained.OriginFactors

/-! Absolute charge of the order-two labels whose supports leave the short buffer,
LowWindowRetainedBound, L2050–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset ExpPolynomialTerms

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice)

@[expose] noncomputable def longOriginLabels (L : Finset (StepLabel Lattice Lattice))
    (o : Lattice) :=
  (originLabels L o 0).filter (fun a => ¬ X.supp a ⊆ wide X.g X.T' X.M 22 {o})

theorem long_origin_charge (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepOn ℝ n Lattice Lattice) (P : Finset Lattice) (o : Lattice) (K : ℝ),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 100*(X.g.side:ℝ) ≤ X.M → C ≤ X.M →
      1 ≤ K → CoefBound X.poly (fun _ _ => K⁻¹) K →
      ∀ (L : Finset (StepLabel Lattice Lattice)),
      (∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P) →
      ∑ a ∈ longOriginLabels X L o, labelCharge X a ≤
        15*((X.sites P).card:ℝ)*(Real.exp 1*K)*Real.exp (-K⁻¹*(X.M/C)/2) := by
  obtain ⟨C,hC,h⟩ := long_kind_charge (n := n) (G := Lattice) (G' := Lattice)
  refine ⟨C,hC,?_⟩
  intro X P o K hg hc hM hCM hK hcoef L hL
  let R := retainedBlockSets X P o
  let A := ((X.sites P).card:ℝ)*(Real.exp 1*K)*Real.exp (-K⁻¹*(X.M/C)/2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  unfold longOriginLabels originLabels
  rw [retained_origin_labels X P o 0 L hL]
  rw [filter_image]
  rw [sum_image (fun a _ b _ h => by
    rcases a with ⟨R,k⟩
    rcases b with ⟨S,l⟩
    cases h
    rfl)]
  rw [sum_filter,sum_product]
  rw [sum_comm]
  have hterm (k : TermKind) (hk : k ∈ ordinaryKinds 0) :
      (∑ R' ∈ R, if ¬ X.supp (.term k o R' 0) ⊆ wide X.g X.T' X.M 22 {o}
        then termCharge X k o R' else 0) ≤ 5*A := by
    let R' := R.filter (fun R' => ¬ X.supp (.term k o R' 0) ⊆ wide X.g X.T' X.M 22 {o})
    let S := R'.image (fun R' => (o,R'))
    have hkeys (l : Lattice × Finset Lattice) (hl : l ∈ S) :
        l.1 ∈ P ∧ ¬ X.supp (.term k l.1 l.2 0) ⊆ wide X.g X.T' X.M 22 {l.1} := by
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
      have hs := (term_support_iff X P o r k).mpr (mem_filter.mp hr).1
      exact ⟨hs (ordinary_origin_mem_supp X k o r),(mem_filter.mp hr).2⟩
    have hh := h X P S k K hg hc hM hCM hK hcoef ((ordinaryKinds_mem 0 k).mp hk).1 hkeys
    rw [show S = R'.image (fun R' => (o,R')) from rfl,
      sum_image (fun a _ b _ h => congrArg Prod.snd h)] at hh
    rw [← sum_filter]
    simpa only [show 5*A = 5*((X.sites P).card:ℝ)*(Real.exp 1*K)*
      Real.exp (-K⁻¹*(X.M/C)/2) by dsimp [A]; ring] using hh
  have HH := sum_le_sum hterm
  refine HH.trans ?_
  have hc' : (ordinaryKinds 0).card = 3 := by decide
  rw [sum_const,nsmul_eq_mul,hc']
  push_cast
  dsimp [A]
  ring_nf
  rfl

end SigmaModel.WindowRetained
