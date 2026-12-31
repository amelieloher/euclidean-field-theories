module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.LiftInput
public import SigmaModel.Proofs.FieldLimit.LiftLocal.MobInput

/-! # FieldLiftLocal
L7993–L8034. The scale-local lift, two projected copy errors, and the disjoint
cell residual comparison on the same admitted comparison history. -/

public section

namespace SigmaModel

open FieldLiftLocalAux

theorem FieldLiftLocal.proof : FieldLiftLocal.Stmt := by
  classical
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₁,hL₁,hLift⟩ := lift_inputs n hn φ hφ Ag F
  obtain ⟨L₂,_,hMob⟩ := mob_inputs n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L _ hL hd K A σ hA hr κ Cf O ε P Dlog M₀ hP hM
  have hL₂ : 2 ≤ L := by omega
  by_cases hgood : (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ Cf
  · obtain ⟨hf,hbase,htower⟩ := hgood
    obtain ⟨H₁,hH₁,hLift⟩ := hLift L ((le_max_left _ _).trans hL) hd K A σ hA hr
      κ Cf hf hbase htower P Dlog M₀ hP hM
    obtain ⟨H₂,_,hMob⟩ := hMob L ((le_max_right _ _).trans hL) hd K A σ hA hr
      κ Cf O ε P Dlog M₀ hP hM
    refine ⟨max H₁ H₂,hH₁.trans (le_max_left _ _),?_⟩
    intro H hH d c₁ C₁ hc₁ hcC
    obtain ⟨c₀,hc₀,hMob⟩ := hMob H ((le_max_right _ _).trans hH)
    refine ⟨c₀,hc₀,?_⟩
    intro c hc ρ ζ h hρ hζ hh p hp
    obtain ⟨q,Cp,Cg,Cch,Cs,Cr,ρ₁,hq,hCp,hCg,hCch,hCs,hCr,hρ₁,hLift⟩ :=
      hLift H ((le_max_left _ _).trans hH) d c₁ C₁ hc₁ hcC p hp
    obtain ⟨Dc,P₂,hDc,hP₂,hMob⟩ := hMob c hc ρ hρ p hp
    obtain ⟨C,hC,hCore⟩ := field_analytic n hn p hp L hL₂ ζ h hζ hh
      Cp Cg Cch Cs Cr Dc hCp.le hCg.le hCch hCs.le hCr.le hDc
    refine ⟨0,?_⟩
    intro Jorder _ Cjet
    obtain ⟨P₁,hP₁,hLift⟩ := hLift Jorder Cjet
    refine ⟨C,max P₁ P₂,hC,lt_max_of_lt_left hP₁,?_⟩
    intro Pper hPper
    obtain ⟨B₁,hB₁,hLift⟩ := hLift Pper ((le_max_left _ _).trans hPper)
    obtain ⟨B₂,hB₂,hMob⟩ := hMob Pper ((le_max_right _ _).trans hPper)
    refine ⟨max B₁ B₂,lt_max_of_lt_left hB₁,?_⟩
    intro β r B b S Y J T _ s hs hrem hB k m hist D hD o a j hSj hmar
    have b1 := (le_max_left B₁ B₂).trans hB
    have j1 := (le_max_left B₁ B₂).trans hSj
    have b2 := (le_max_right B₁ B₂).trans hB
    have hLift' := hLift cg cs Cst O ε β r B b S Y J T hs hrem b1 hist D hD a j j1 hmar
    have hkN : k ≤ s.N := hmar.1.le.trans hmar.2.1
    have hkJ : k < J := hist.2.2.2.2.1
    have hBk := (field_scale_bounds hn hL₂ (hB₁.le.trans b1) hrem
      (hs.strength k hkN).2.1).2.1
    have hMob' := hMob β b S Y J k hkJ T hs (b2.trans hBk) hist j hmar
    have hT : 2 ≤ T k := by
      have h := hLift'.weight_period
      have hm := hLift'.m_one
      exact_mod_cast (by nlinarith : (2 : ℝ) ≤ T k)
    have hres := hCore T J k hkJ.le φ b S Ag β r m q ρ₁
      hLift'.beta_pos hLift'.m_one hLift'.strength hLift'.m_bound hLift'.length
      (by linarith) hρ₁ hLift'.positive hLift'.scale_sum hLift'.period hLift'.fits
      hLift'.weight_period hLift'.compatible hLift'.regular (coarse_neighbor_ne hT)
      hLift'.chord D hLift'.smooth hLift'.kernel_range hLift'.collar hLift'.gradient
      ρ c _ hMob'.hpos hMob'.smooth hMob'.direction hMob'.trace hMob'.observed o a j hLift'.copies
    rw [hs.grid]
    exact hres
  · refine ⟨2,le_rfl,?_⟩
    intro H hH d c₁ C₁ hc₁ hcC
    refine ⟨1,one_pos,?_⟩
    intro c hc ρ ζ h hρ hζ hh p hp
    refine ⟨0,fun _ _ _ => ⟨1,1,one_pos,one_pos,fun _ _ => ⟨2,one_lt_two,?_⟩⟩⟩
    intro β r B b S Y J T _ s hs
    exact (hgood ⟨hs.form,hs.base,hs.tower⟩).elim

end SigmaModel
