module

public import SigmaModel.Proofs.Step.MaskChangeDisk.Change
public import SigmaModel.Proofs.Step.MaskChangeDisk.Inputs

/-! RestoredMaskChangeDiskSums (L2075–L2080, L2130–L2137, L7023–L7033). -/

public section

namespace SigmaModel

open Classical

theorem RestoredMaskChangeDiskSums.proof_of (hL : ExpLogDisk.Stmt)
    (hE : EnergyTerms.Stmt) : RestoredMaskChangeDiskSums.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have hl := MaskChangeDisk.raw_smooth_uniform hL hn hCl
  have he := MaskChangeDisk.energy_slopes_uniform hE hn hCl
  have hg := MaskChangeDisk.geometry_uniform hn hCl
  have h₂ := Uniformly.and hn₂ he hg (fun _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ h => h)
  apply Uniformly.mono hn₂ (Uniformly.and hn₂ hl h₂ (fun _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ h => h))
  intro m K X₀ hK hN H G G' _ _ D X r δ κ w U hopen hO hT hJ e v h a ha
  dsimp only
  intro hguard
  let T := (X 0).T'
  have hb : ∀ z ∈ U, X₀.Admits r δ κ (D z) true := by
    intro z hz
    obtain ⟨_, hbulk, _, _, _, _⟩ := hO z hz
    exact hbulk
  have ht := MaskChangeDisk.make_tests hCl H.1 H.2.1 H.2.2 hopen hb hJ h a ha hguard
  intro Y P V
  let W := fun x => V (T.proj x)
  obtain ⟨ε, hε, hsub, hM⟩ := ht.rest_majorized a ha (T.lift Y) W
  refine ⟨ε, hε, hsub, hM.restrict_indices (fun Q => Q.image T.proj = P),
    fun Q => ht.rest_holo (T.lift Y) Q.1 W, ?_⟩
  have hE (Q : Finset Lattice) :
      (X₀.restoration (D a) h).energyChange (T.lift Y) Q W =
        (X₀.restoration (D 0) h).energyChange (T.lift Y) Q W :=
    MaskChangeDisk.energyChange_eq X₀ h (D a) (D 0) (T.lift Y) Q W
  change Summable fun Q : {Q : Finset Lattice // Q.image T.proj = P} =>
    ‖(X₀.restoration (D a) h).energyChange (T.lift Y) Q.1 W‖
  simp only [hE]
  exact (ht.energy_changes (T.lift Y) W).subtype _

end SigmaModel



