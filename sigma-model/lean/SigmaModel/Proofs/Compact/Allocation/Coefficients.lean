module

public import SigmaModel.Proofs.Compact.Allocation.Literal
public import SigmaModel.Proofs.Compact.Allocation.Numerics
public import SigmaModel.Proofs.Compact.GridFacts.Partition
public import SigmaModel.Proofs.Compact.Profiles.Penalty

/-!
# CompactAllocationCoefficients (P2:L1130–1143)
-/

public section

open SigmaModel.Compact SigmaModel.Compact.AllocationProof

namespace SigmaModel

theorem CompactAllocationCoefficients.proof : CompactAllocationCoefficients.Stmt := by
  have hprofile := CompactPenaltyProfile.proof
  intro φ hφ C₁ c₁ hC₁ hc₁ f
  obtain ⟨c,C,A,cw,hc,hC,hA,_,_,_,_,hpen⟩ := hprofile f
  let G := C * (2 ^ (5/2 : ℝ))^2 / c
  have hG : 0 < G := by dsimp [G]; positivity
  obtain ⟨_,_,Lgrid,_,hgrid⟩ := CompactGridPartition.proof φ hφ
  obtain ⟨B₁,hB₁,hmass₁⟩ := input_exp_mass hc₁
  let K := 2*C₁*B₁
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨X,hX,hfine⟩ := fine_scale hG hK hA
  obtain ⟨Lbig,hbig⟩ := exists_nat_ge X
  let L₀ := max 10 (max Lgrid Lbig)
  refine ⟨G,hG,L₀,le_max_left _ _,?_⟩
  intro L hL C₂ c₂ hC₂ hc₂
  have hLgrid : Lgrid ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLbig : Lbig ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLX : X ≤ L := hbig.trans (by exact_mod_cast hLbig)
  have hLpos : 0 < (L:ℝ) := by linarith
  let R := K * (L:ℝ)^(-9/10 : ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨hfrow,hfcol⟩ := hfine (L:ℝ) hLX
  obtain ⟨B₂,hB₂,hmass₂⟩ := input_exp_mass hc₂
  let N := C₂*B₂
  let D := 2+C₂
  let E := 4+C₂
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨h₀,k₀,hh₀,hk₀,hlocal⟩ := local_scales hG hA hN hD hE
  let τ₀ := C₁ * (L:ℝ)^(-9/10 : ℝ) * B₁ / (C₂*B₂)
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  refine ⟨h₀,k₀,τ₀,hh₀,hk₀,hτ₀,?_⟩
  intro d hd hf hh hk hτ g M hg hgL
  dsimp only
  obtain ⟨hi,_,hqrow,hq,hadj⟩ := hgrid g hg (hgL ▸ hLgrid)
  have hcard := block_card g hi
  obtain ⟨hr₁,hcol₁,_⟩ := hmass₁ g hadj hcard
  obtain ⟨hr₂,hcol₂,hn₂⟩ := hmass₂ g hadj hcard
  have hτ' : 0 < d.τ := hd.2.2.2.2.1
  have hτsmall : C₂*d.τ*B₂ ≤ C₁ * (g.L:ℝ)^(-9/10 : ℝ)*B₁ := by
    rw [hgL]
    have h := (le_div_iff₀ (mul_pos hC₂ hB₂)).mp hτ
    linarith
  obtain ⟨ha,har,han,hac,hanc⟩ :=
    aCoeff_bounds g M hC₁ hC₂ hτ' hr₁ hcol₁ hr₂ hcol₂ hn₂ hτsmall
  obtain ⟨hb,hbr,hbc⟩ := bCoeff_bounds g φ hC₂ (fun Y x => (hq Y x).1) hqrow
  let a := g.aCoeff C₁ c₁ C₂ c₂ d.τ M
  let b := g.bCoeff φ C₂
  have hReq : 2*C₁*(g.L:ℝ)^(-9/10 : ℝ)*B₁ = R := by
    rw [hgL]
    dsimp [R,K]
    ring
  have hrows : RowColumns g (Allocation.literal g d G a b) R N D E := by
    refine ⟨ha,hb,?_,han,?_,hanc,hbr,hbc⟩
    · intro f
      change ∑ e, a (.inl f) e ≤ R
      rw [← hReq]
      exact har f
    · intro e
      change ∑ f, a (.inl f) e ≤ R * ((g.L : ℝ)+1)^2
      rw [← hReq]
      exact hac e
  obtain ⟨hh1,hnsmall,hksmall,hncol,hkcol⟩ := hlocal d.h d.kpen hh hd.2.1 hk
  have hpf : PenaltyBounds d c C A := by
    refine ⟨hc,hC,hA,?_⟩
    intro s hs t ht
    simpa only [Tests.B,hf] using (hpen s hs).2.1 t ht
  change A * R ≤ 1/4 at hfrow
  have hfsmall : A * (R + Real.sqrt d.kpen * D) ≤ 1/2 := by linarith
  refine ⟨?_,?_⟩
  · exact literal_bounds g d a b hG hd.2.1 hh1 hR.le hN.le hD.le hrows
      (by simpa only [hgL] using hfcol) hncol hkcol
  · intro n _ q V S _ htransfer
    exact literal_dominates g d a b hd hpf hrows hfsmall hnsmall φ q V S htransfer

end SigmaModel
