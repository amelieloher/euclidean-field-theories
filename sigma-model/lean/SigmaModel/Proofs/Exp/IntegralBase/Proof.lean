module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Statements.Exp.Local
public import SigmaModel.Statements.Exp.Assembly
public import SigmaModel.Proofs.Exp.IntegralBase.UniformAssembly
public import SigmaModel.Proofs.Exp.IntegralBase.Scales
public import SigmaModel.Proofs.Exp.IntegralBase.SelectionJet
public import SigmaModel.Proofs.Exp.IntegralBase.PowerUniform

/-! SelectionIntegralBase, paper L1487–L1514, L1566–L1578 and L1660–L1675. -/

public section

namespace SigmaModel

open Classical MeasureTheory Filter
open scoped Matrix
open IntegralBase

theorem SelectionIntegralBase.proof_of
    (hDensity : DensityTransfer.Stmt) (hMark : MarkedJet.Stmt)
    (hFail : FailureBound.Stmt) (hLarge : LargeStep.Stmt)
    (hLocal : WeightLocal.Stmt) (hMeas : IntegrandBounded.Stmt) :
    SelectionIntegralBase.Stmt := by
  intro n Cl hn hCl
  apply uniform_assembly hn hLarge (hDensity.1 n Cl hn hCl) (hDensity.2 n Cl hn hCl)
    (hMark n Cl hn hCl) (hFail n Cl hn hCl) (hLocal n Cl hn hCl) (hMeas n Cl hn hCl)
    (fun md mf => 160 + 3*(md+mf))
  intro ms md mm mf ml mi L σ a W Kc Cs Cd Cm Cf Clocal Ci hL hW hKc hCs hCd hCm hCf hClocal hCi
  obtain ⟨Cg,hCg,hgeom⟩ := support_geometry
  obtain ⟨C₀,hC₀',hp⟩ := power_part_uniform
  obtain ⟨D,hD,hcut⟩ := cutoff_jets n W Kc (zero_lt_one.trans_le hW) (zero_lt_one.trans_le hKc)
  let Kb : ℝ := (20*L+1)^2
  let Kd' := max Cd Cf
  let Kpoly := 9*Kd'^2*(1+Cg*Kb)^(md+mf)*
    (9+(D+4)*9*(1+Cg*Kb))^8*(1+Cg)^64
  let K := max C₀ (max Kpoly (max (2*Cm)
    (max Cf (max Cs (max Cd (max Clocal (max Ci 1)))))))
  let S := max 1 (max (4*(5*(L : ℝ)+1)) (max (2*Cl.R) (4*Cm*(67:ℝ)^2*(Kb+1))))
  have hK : 1 ≤ K := by dsimp [K]; simp
  refine ⟨K,S,hK,le_max_left _ _,?_⟩
  intro P H k X₀ hX₀ hlarge hs hd hm hf hl hi
  have hKp : max C₀ (max Kpoly (max (2*Cm)
    (max Cf (max Cs (max Cd (max Clocal (max Ci 1))))))) ≤ K := le_rfl
  simp only [max_le_iff] at hKp
  obtain ⟨hC₀K,hKpoly,hCm'',hCf',hCs',hCd',hClocal',hCi',_⟩ := hKp
  have hCm' : Cm ≤ K := by linarith only [hCm'',hCm]
  dsimp only [Stepwise] at hs hd hm hf hl hi ⊢
  intro 𝕜 inst G G' instG instG' X r δ κ hX hreg
  subst X₀
  have Hs' := hs 𝕜 G G' X r δ κ rfl (hreg.mono hCs')
  have Hd' := hd 𝕜 G G' X r δ κ rfl (hreg.mono hCd')
  have Hm' := hm 𝕜 G G' X r δ κ rfl (hreg.mono hCm')
  have Hf' := hf 𝕜 G G' X r δ κ rfl (hreg.mono hCf')
  have Hl' := hl 𝕜 G G' X r δ κ rfl (hreg.mono hClocal')
  have Hi' := hi 𝕜 G G' X r δ κ rfl (hreg.mono hCi')
  obtain ⟨ε,Cκ,Ccov,hS,hO,hG⟩ := hX₀.kernels
  have hg := hO.grid.lawful
  have hc := hreg.coarse
  have hR : 0 < Cl.R := by
    have h := hCl.radius
    by_contra! hr
    nlinarith only [hCl.radius,mul_nonpos_of_nonneg_of_nonpos hCl.c_pos.le hr,
      Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)]
  have havg : X.O.avg = X.g.avg := hO.step.2.2.1
  have hS' : X.S.rStar = Cl.R := by rw [hS]; rfl
  have ⟨hM,hmask,hu,hu''⟩ := large_geometry X.toStepData L Cl.R S hX₀.side hS' hR
    (by dsimp [S]; simp) (by dsimp [S]; simp) hlarge
  have hR' : 0 < X.S.rStar := hS'.symm ▸ hR
  have hU := hlarge.ratioU
  have hW' : 0 < X.W := by rw [hX₀.scaleW]; linarith only [hW]
  have hKc' : 0 < X.Kc := by rw [hX₀.scaleK]; linarith only [hKc]
  have hcut' : ∀ s, CutoffJets X s D := fun s => hcut X s hX₀.scaleW hX₀.scaleK hU.1 hu hU.2.2
  intro w N hw hw' hN hN' hNconn
  have hside : X.g.side ≤ X.M := by
    exact_mod_cast (show (X.g.side : ℝ) ≤ X.M by
      linarith only [hM,Nat.cast_nonneg (α:=ℝ) (cutRange X.M)])
  have hu' := hU.1.trans_le hU.2.1
  let : NeZero n := ⟨by omega⟩
  have hTransfer : MarginalTransfer X (r := r) md Cd := by
    intro C base A a b htests V η hgood D' Km C₀'' w' N' hΦ hint
    let B := X.selections.support C
    let m := StepOn.patternOf C
    let I₀ := physicalSites X B C
    let I := readSites X B C
    let Ψ := localIntegrand X C base A a b
    let Φ := majorant X C V η D' Km C₀'' w' N'
    have hI₀ := physical_subset_read X B C
    have hI := read_subset_free X B C
    obtain ⟨M,hM'⟩ := htests.bounded
    have hs := Hs' B m η I₀ I Ψ V hI₀ hI hgood htests.outLocal htests.measurable
      htests.inLocal htests.small (fun W _ q j R => htests.smooth W q j R)
      ⟨M,fun W _ q j hj R hR => hM' W q j hj R hR⟩
    have hd := Hd' B m η I₀ I Ψ Φ V hI₀ hI hgood htests.outLocal htests.measurable
      htests.inLocal htests.small (fun W _ q j R => htests.smooth W q j R)
      ⟨M,fun W _ q j hj R hR => hM' W q j hj R hR⟩ hΦ hint
    exact ⟨hs,hd⟩
  have hMarked : MarkForSelection X Cm := by
    intro C hbase A hA V q hV
    obtain ⟨hp,hg',hn',_⟩ := base_state_good X hbase hV q
    exact Hm' ⟨X.selections.support C,StepOn.patternOf C,V,q⟩ (fixedAct X C) A hA
      hp hg' (fun h => (hn' h).elim) hn'
  have hFailure : FailureForSelection X md mf Cf := by
    intro C hbase V hV η
    obtain ⟨_,_,_,hs⟩ := base_state_good X hbase hV (X.parent V)
    exact Hf' (X.selections.support C) (StepOn.patternOf C) V η
      (readSites X (X.selections.support C) C) (failures C)
      (fun l hl => hs l (Finset.mem_filter.mp hl).1)
  have hUnanchored C hbase := selection_jet X hreg.order hreg.smooth hreg.cover hg hc havg hM
    hR' hU.1 hmask hX₀.sym hKc' hW' hu' hu'' hside hlarge.normal.big md mf D C₀ Cd Cm Cf hD
    hC₀' hCd hCf hcut' (hp r hreg.order) w hw hw' N hN hN' hTransfer hMarked hFailure Hl'
    (fun C B V A hC hB hV => (Hi' C B V A hC hB hV).1) C hbase
  refine ⟨fun C hbase V hV j A => (hUnanchored C hbase V hV).1 j A,?_⟩
  intro C hbase o ho
  have hMp : 1 ≤ X.M' := by
    exact_mod_cast (show (1:ℝ) ≤ X.M' from (le_max_left _ _).trans hlarge.range.2)
  obtain ⟨hcard,hBcard,hdist⟩ := hgeom X.T' X.M' X.supp C hMp hbase.1
  have hB' : (X.g.block.card : ℝ) ≤ Kb := by
    dsimp [Kb]
    exact_mod_cast block_card_bound X hg L hX₀.side
  have hKb : 1 ≤ Kb := by
    dsimp [Kb]
    exact one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L])
  exact anchored_integral_bound X C hg hc hside hbase hreg.order md mf D C₀ Cd Cm Cf Cg Kb K S
    hD (zero_le_one.trans hC₀') hCd hCm hCf hCg hKb hB' hK (le_max_left _ _) hCm'' hCf'
    hC₀K (by dsimp [S]; simp) hKpoly hlarge hcard hBcard hdist w (fun κ => (hw κ).nonneg) N hN
    (Hl' C hbase.2.1) (hUnanchored C hbase) o ho

end SigmaModel
