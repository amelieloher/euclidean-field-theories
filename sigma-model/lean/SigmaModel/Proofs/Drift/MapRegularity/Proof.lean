module

public import SigmaModel.Proofs.Drift.MapRegularity.PlaneAssembly
public import SigmaModel.Proofs.Drift.MapRegularity.SquareValueAssembly
public import SigmaModel.Proofs.Drift.MapRegularity.InputDistances

/-!
# DriftMapRegularity

L2341–2348. The scalar line is uniformly invertible on every
compatible quotient. Wick expansion expresses each correction
as a finite family of connected diagrams. The weighted line
bounds and the square limits give the fixed plane and finite statements.
-/

public section

open Filter Set
open scoped ENNReal Topology Matrix

namespace SigmaModel

namespace DriftMapRegularity

private theorem regularity_aux : DriftMapRegularity.Stmt := by
  classical
  intro φ hφ F d hd
  obtain ⟨a₀,h₀,ha₀,hh₀,hhF,hparam⟩ := scalar_parameters φ hφ F
  let a := a₀/4
  let c := a/18/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,h₀,hc,hh₀,hhF,?_⟩
  intro h hh hsmall
  obtain ⟨ε,M₀,hε,hM₀,L₀,hsetup⟩ := hparam h hh hsmall
  obtain ⟨L₁,hL₁⟩ := exists_nat_ge (24*a₀/h)
  refine ⟨ε/2,half_pos hε,max L₀ L₁,?_⟩
  intro L _ hL B hB
  let g := ordinaryGrid φ L
  obtain ⟨Ag,hg,hscalar⟩ := hsetup L ((le_max_left _ _).trans hL)
  have hLpos : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have hside : g.side = L := rfl
  have hLreal : 24*a₀/h ≤ (L:ℝ) :=
    hL₁.trans (by exact_mod_cast (le_max_right L₀ L₁).trans hL)
  have hsc : 24*a₀ ≤ h * L := by
    have := (div_le_iff₀ hh).mp hLreal
    linarith
  have hs₀ : a₀/g.side ≤ h/4 := by
    rw [hside, div_le_iff₀ hLpos]
    nlinarith
  have hscale : a*6 ≤ h/4*g.side := by
    dsimp only [a]
    rw [hside]
    linarith
  let R := M₀*(L:ℝ)^2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hs (κ : Lattice → ℝ) (hk : IsDriftScalar F h ε κ) :
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p) ∧
      ∃ C, g.IsCovariance κ C ∧
        ∀ x y, |C x y| ≤ R * Real.exp (-(a₀/g.side)*euclNorm (y-x)) := by
    simpa only [hside, R] using hscalar κ hk
  obtain ⟨M,hM,hline⟩ := scalar_line_assembly hg hh hε ha₀ hR hs₀ hs (by omega : 0 < d) 4
  let B' := B*foldLineFactor h
  let C₀ := correctionBudget g d 2 4 a B' M + correctionBudget g d 4 4 a B' M +
    correctionBudget g d 6 4 a B' M
  have hC₀ : 0 < C₀ := by
    exact add_pos (add_pos (correction_budget_pos _ _ _ _ _ _ _ (zero_le_one.trans hM))
      (correction_budget_pos _ _ _ _ _ _ _ (zero_le_one.trans hM)))
      (correction_budget_pos _ _ _ _ _ _ _ (zero_le_one.trans hM))
  let E := foldLineFactor h
  have hE : 1 ≤ E := foldLineFactor_ge_one h
  let C := C₀*E^4
  have hC : 0 < C := mul_pos hC₀ (pow_pos (zero_lt_one.trans_le hE) _)
  refine ⟨C,hC,?_⟩
  intro κ κ' A A' hκ hκ' hK hK' dist hT m hm δ
  have hF := hT 4 (Or.inl rfl)
  have hG := hT 6 (Or.inr rfl)
  have hF₀ : IsDriftTensor h A.F := hF.1
  have hF₁ : IsDriftTensor h A'.F := hF.2.1
  have hG₀ : IsDriftTensor h A.G := hG.1
  have hG₁ : IsDriftTensor h A'.G := hG.2.1
  have hδf : δ ≠ ∞ := plane_distance_finite hh hκ.1 hκ'.1 A A' hB.le
    hF.2.2.1 hF.2.2.2 hG.2.2.1 hG.2.2.2
  let Δ := δ.toReal
  have hΔ : 0 ≤ Δ := ENNReal.toReal_nonneg
  have hδ : ENNReal.ofReal Δ = δ := ENNReal.ofReal_toReal hδf
  have heκ := FreeStep.even_of_turn (fun x => (hκ.2.2.1 x).1)
  have heκ' := FreeStep.even_of_turn (fun x => (hκ'.2.2.1 x).1)
  obtain ⟨r₀,hr₀,hr₁,hline₀⟩ := hline κ κ' hκ hκ'
  obtain ⟨r₁,hr₁',hscalar₁⟩ := scalar_mix_neighbourhood hh hε hκ hκ'
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁'
  have hrle : r ≤ 1 := (min_le_left _ _).trans hr₁
  have hsub (u : ℝ) (hu : u ∈ Ioo (-r) (1+r)) : u ∈ Ioo (-r₀) (1+r₀) :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,
      hu.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩
  have hsub' (u : ℝ) (hu : u ∈ Ioo (-r) (1+r)) : u ∈ Ioo (-r₁) (1+r₁) :=
    ⟨(neg_le_neg (min_le_right _ _)).trans_lt hu.1,
      hu.2.trans_le (add_le_add_right (min_le_right _ _) _)⟩
  have hδplane {X : Type} [AddCommGroup X] (P : Periods X) :=
    folded_plane_variation P hh hΔ hκ.1 hκ'.1 heκ heκ' A A' hK hK'
      hF₀ hF₁ hG₀ hG₁ (by rw [hδ])
  have hmpos : 0 < m := by rcases hm with rfl | rfl | rfl <;> decide
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
  simp only [Nat.succ_eq_add_one] at hm
  have hk : k+1 ≤ 6 := by rcases hm with h | h | h <;> omega
  let J := correctionBudget g d (k+1) 4 a B' M
  have hJ : 0 < J := correction_budget_pos _ _ _ _ _ _ _ (zero_le_one.trans hM)
  have hJle : J ≤ C₀ := by
    have h₁ := correction_budget_pos g d 2 4 a B' M (zero_le_one.trans hM)
    have h₂ := correction_budget_pos g d 4 4 a B' M (zero_le_one.trans hM)
    have h₃ := correction_budget_pos g d 6 4 a B' M (zero_le_one.trans hM)
    rcases hm with h | h | h <;> dsimp only [J,C₀] <;> rw [h] <;> linarith
  have hJleC : J ≤ C := hJle.trans
    (le_mul_of_one_le_right hC₀.le (one_le_pow₀ hE))
  have huniform {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
      [DecidableEq X] [DecidableEq Y] (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
      (Δ' : ℝ) (hΔ' : 0 ≤ Δ')
      (h₂ : driftTensorNorm P.dist (h/4) ((A.fold P).entry 2 - (A'.fold P).entry 2) ≤
        ENNReal.ofReal Δ')
      (h₄ : driftTensorNorm P.dist (h/4) ((A'.fold P).F - (A.fold P).F) ≤ ENNReal.ofReal Δ')
      (h₆ : driftTensorNorm P.dist (h/4) ((A'.fold P).G - (A.fold P).G) ≤ ENNReal.ofReal Δ') :=
    finite_uniform_entry hg hk ha hh hB.le hM hscale A A' hF₀ hF₁ hG₀ hG₁
      hF.2.2.1 hF.2.2.2 hG.2.2.1 hG.2.2.2 P Q hPQ hr hrle hΔ' h₄ h₆
      (fun u hu => hline₀ P Q hPQ (A.fold P) (A'.fold P)
        (by simp [DriftTensors.fold,hK]) (by simp [DriftTensors.fold,hK'])
        Δ' hΔ' h₂ u (hsub u hu))
  constructor
  · have hval (u : ℝ) (hu : u ∈ Ioo (-r) (1+r)) (p : Fin 2) (I : Fin (k+1) → Lattice)
        (w : Fin (k+1) → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
        ∃ V, Tendsto (fun q : ℕ =>
          let P := Periods.square (L*(q+3)) (L*(q+3))
          let Q := Periods.square (q+3) (q+3)
          let D := driftFiniteCorrections (driftAverageMatrix g P Q)
            ((A.fold P).mix (A'.fold P) u) (k+1)
          (if p = 0 then D.1 else D.2) (Q.proj ∘ I) w) atTop (𝓝 V) := by
      obtain ⟨_,Cplane,hCov,hCb⟩ := hs _ (hscalar₁ u (hsub' u hu))
      have hscalarQ (q : ℕ) :=
        hline₀ (Periods.square (L*(q+3)) (L*(q+3))) (Periods.square (q+3) (q+3))
          (ObsFold.square_coarse φ L (q+3)) (A.fold _) (A'.fold _)
          (by simp [DriftTensors.fold,hK]) (by simp [DriftTensors.fold,hK'])
          (Δ*E) (mul_nonneg hΔ (zero_le_one.trans hE)) (hδplane _).1 u (hsub u hu)
      exact square_mix_value_limit hg hh ha hB.le hM hscale A A' hK hK'
        (scalar_abs_summable hh.le hκ) (scalar_abs_summable hh.le hκ')
        hF₀ hF₁ hG₀ hG₁ hF.2.2.1 hF.2.2.2 hG.2.2.1 hG.2.2.2 u
        ⟨by linarith [hu.1], by linarith [hu.2]⟩ hCov (by rw [hside]; positivity) hR hCb
        I w hw p (fun q => (hscalarQ q).1)
        (fun q x y k l => by simpa using (hscalarQ q).2.2.2.1 0 (by decide) x y k l)
        (fun q x y k => by simpa using (hscalarQ q).2.2.2.2 0 (by decide) x y k)
    obtain ⟨D,hD,hBnd⟩ := plane_correction_assembly A A' hr hc.le hJ.le
      (mul_nonneg hΔ (zero_le_one.trans hE)) hval
      (fun u hu q => folded_mix_eq _ hh (scalar_abs_summable hh.le hκ)
        (scalar_abs_summable hh.le hκ') A A' hK hK' hF₀ hF₁ hG₀ hG₁ u)
      (fun q p I w => huniform _ _ (ObsFold.square_coarse φ L (q+3)) (Δ*E)
        (mul_nonneg hΔ (zero_le_one.trans hE)) (hδplane _).1
        (hδplane _).2.1 (hδplane _).2.2 p _ w)
    refine ⟨D,r,hr,hD,?_⟩
    intro p
    have hfactor (j : ℕ) (hj : j ≤ 3) :
        ENNReal.ofReal J * ENNReal.ofReal (Δ*E)^j ≤ ENNReal.ofReal C * δ^j := by
      rw [ENNReal.ofReal_mul hΔ,hδ,mul_pow,← ENNReal.ofReal_pow (zero_le_one.trans hE)]
      calc
        _ = ENNReal.ofReal (J*E^j) * δ^j := by
          rw [ENNReal.ofReal_mul hJ.le]
          ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (mul_le_mul hJle (pow_le_pow_right₀ hE (hj.trans (by decide : 3 ≤ 4)))
            (pow_nonneg (zero_le_one.trans hE) _) hC₀.le)) zero_le
    refine ⟨(hBnd p).1, ?_, ?_⟩
    · intro j hj u hu
      exact ((hBnd p).2.1 j hj u hu).trans (hfactor j hj)
    · exact (hBnd p).2.2.trans (by simpa only [pow_one] using hfactor 1 (by decide))
  · intro X Y _ _ _ _ _ _ P Q hPQ
    let V := A.fold P
    let V' := A'.fold P
    let δ' := ∑ j ∈ ({2,4,6} : Finset ℕ), driftTensorNorm P.dist (h/2) (V.entry j - V'.entry j)
    let Δ' := if δ' = ∞ then Δ*E else δ'.toReal
    have hΔ' : 0 ≤ Δ' := by dsimp [Δ']; split_ifs <;> positivity
    have hδ' : ENNReal.ofReal Δ' ≤ δ' := by
      dsimp [Δ']; split_ifs with h
      · rw [h]; exact le_top
      · exact (ENNReal.ofReal_toReal h).le
    have hb : driftTensorNorm P.dist (h/4) (V.entry 2 - V'.entry 2) ≤ ENNReal.ofReal Δ' ∧
        driftTensorNorm P.dist (h/4) (V'.F - V.F) ≤ ENNReal.ofReal Δ' ∧
        driftTensorNorm P.dist (h/4) (V'.G - V.G) ≤ ENNReal.ofReal Δ' := by
      dsimp only [Δ']
      split_ifs with h
      · exact hδplane P
      · rw [ENNReal.ofReal_toReal h]
        exact finite_variation_rate P V V' hh
    have hfinite := huniform P Q hPQ Δ' hΔ' hb.1 hb.2.1 hb.2.2
    refine lineBound_mono hJleC hδ' (lineBound_of_entrywise hJ.le hΔ' ?_ ?_)
    · intro p I w u hu
      have hsmooth := ((hfinite p I w).1 u
        ⟨by linarith [hu.1],by linarith [hu.2]⟩).of_le
        (show (3 : WithTop ℕ∞) ≤ 4 by norm_num)
      by_cases hp : p = 0 <;> simpa only [hp, ite_true, ite_false] using hsmooth
    · intro p I w hw j hj u hu
      have hbound := (hfinite p I w).2.2 u ⟨by linarith [hu.1],by linarith [hu.2]⟩
        j (hj.trans (by decide)) hw
      by_cases hp : p = 0 <;> simpa only [hp, ite_true, ite_false] using hbound

end DriftMapRegularity

theorem DriftMapRegularity.proof : DriftMapRegularity.Stmt := DriftMapRegularity.regularity_aux

end SigmaModel
