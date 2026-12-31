module

public import YMFlow.M2.Proofs.Comparison.Near

/-!
# p.comparison: a near tuple (Steps 2-4 of the proof, 09:381-412)

`near_point`: at a field `B°` with `|B°| ≤ (log β)^D` and a tuple `e_1, …, e_{j+1}` near `e_1`, the cube `Y`
of radius `R ≈ (log β)^6` around the projection of `e_1`, the field `B_T = (β'/β)^{1/2} B°` on `Y` and
l.smallball give an event of probability at least `exp(-(log β)^{D_E})` on which a gauge transformation brings
`β^{1/2} log U'` within `δ` of `B°` on `Y`; the event setting of `exists_setting`, l.onevent with `p = 1`
and the first moment give a field `V` of the event with `|∂Ψ(B(V))| ≤ C_v`; and `psi_lip` compares
`∂Ψ(B°)` with `∂Ψ(B(V))`, the fields being within `δ` on the links within `R - 1` of `e_1`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem scale_identity {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β') :
    β ^ ((1 : ℝ) / 2) = (β / β') ^ ((1 : ℝ) / 2) * β' ^ ((1 : ℝ) / 2) := by
  rw [Real.div_rpow hβ.le hβ'.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hβ' _).ne']

/-- The good event of l.smallball is contained in the good event at the scale `β`. -/
theorem smallBall_good {L : ℕ+} {c₁ β β' δ η D₀ : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (hδ : (β / β') ^ ((1 : ℝ) / 2) * β' ^ (-D₀) < δ) {o : Pt (Torus L)} {R : ℕ}
    {T : Field (Torus L) (Lie N)} {U : Field (Torus L) (SU N)} (hη : η = β' ^ (-D₀))
    (h : ∃ g : Gauge (Torus L) N, ∀ e, LinkOfCubeSideT (o - proj L (fun _ => (R : ℤ))) (2 * R) e →
      absSU (gaugeAct g U e) < c₁ ∧
        ‖β' ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U e) - (β' / β) ^ ((1 : ℝ) / 2) • T e‖ ≤ η) :
    ∃ g, U ∈ goodFields c₁ (β ^ ((1 : ℝ) / 2)) δ o R T g := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, mem_goodFields_iff.2 fun eT heT => ?_⟩
  obtain ⟨h1, h2⟩ := hg eT (linkOfCubeSideT_of_linkOfCubeT heT)
  refine ⟨h1, ?_⟩
  set κ := (β / β') ^ ((1 : ℝ) / 2) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (div_pos hβ hβ') _
  have hinv : (β' / β) ^ ((1 : ℝ) / 2) = κ⁻¹ := by
    rw [hκ, ← Real.inv_rpow (div_pos hβ hβ').le, inv_div]
  have : β ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U eT) - T eT =
      κ • (β' ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U eT) - (β' / β) ^ ((1 : ℝ) / 2) • T eT) := by
    rw [scale_identity hβ hβ', hinv, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hκ0.ne',
      one_smul, mul_comm]
  rw [this, norm_smul, Real.norm_of_nonneg hκ0.le]
  calc κ * ‖β' ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U eT) - (β' / β) ^ ((1 : ℝ) / 2) • T eT‖
      ≤ κ * β' ^ (-D₀) := by rw [← hη]; exact mul_le_mul_of_nonneg_left h2 hκ0.le
    _ < δ := hδ

/-- **A near tuple** (Steps 2-4 of the proof). -/
theorem near_point (k : Cst) {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c : ℝ} {Cj : ℕ → ℝ}
    {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {H : HaarChart N} {n : ℕ} {Ω₀ : Type}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}
    (hy : Hyp k F m hm1 W H n P) {c₁ : ℝ} (hc₁ : LogRadius N c₁) (χ₀ : ℝ → ℝ) {DE D D₀ δ Cv : ℝ}
    (hDE : 6 ≤ DE) (X₀ : Lie N) (hX₀ : ‖X₀‖ = 1)
    (hAvg : ∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ D + 1) →
      AvgAt F m hm1 W P Z B)
    (hSB : ∀ (o : Pt (Torus (F.side (m + 1)))) (d : ℕ), (d : ℝ) ≤ Real.log (F.βs (m + 1)) ^ D₀ →
      ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
      (∀ e, LinkOfCubeSideT o d e → ‖B e‖ ≤ Real.log (F.βs (m + 1)) ^ D₀) →
      ENNReal.ofReal (Real.exp (-(Real.log (F.βs (m + 1)) ^ DE))) ≤ F.law (m + 1) hm1
        {U | ∃ g : Gauge (Torus (F.side (m + 1))) N, ∀ e, LinkOfCubeSideT o d e →
          absSU (gaugeAct g U e) < c₁ ∧
            ‖F.βs (m + 1) ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U e) - B e‖ ≤ F.βs (m + 1) ^ (-D₀)})
    {j' : ℕ} (hj : j' < 3) (as : Fin (j' + 1) → LieIdx N)
    (hOE : ∀ (S : EventSetting F m hm1 c₁ χ₀ DE) (o' : Pt ℤ), proj (F.side (m + 1)) o' = S.o →
      ∀ es : Fin (j' + 1) → Link ℤ,
      (∀ i, InCube o' S.RY (es i).1 ∧ InCube o' S.RY (es i).tgt ∧
        (pdist (es i).1 o' : ℝ) ≤ Real.log (F.βs m) ^ 4) →
      AEMeasurable (fun V => PsiDerivZ F m hm1 W H n P Z (cubeLift o' S.RY (S.Bfld V)) es
          (fun i => lieBasis N (as i))) ((F.law (m + 1) hm1).restrict S.𝒰) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 1 (fun V =>
          PsiDerivZ F m hm1 W H n P Z (cubeLift o' S.RY (S.Bfld V)) es (fun i => lieBasis N (as i))) ≤
        ENNReal.ofReal Cv)
    {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D)
    (e₁ : Link ℤ) (tl : Fin j' → Link ℤ) {ρ₀ R : ℕ}
    (hdiam : tupleDiam (Fin.cons e₁ tl : Fin (j' + 1) → Link ℤ) ≤ ρ₀)
    (t1 : (ρ₀ : ℝ) ≤ Real.log (F.βs m) ^ 4) (t2 : ρ₀ + 1 ≤ R) (hR : 0 < R)
    (t3 : Real.log (F.βs m) ^ 6 ≤ 2 * (R : ℝ) + 1) (t4 : 2 * (R : ℝ) + 1 ≤ Real.log (F.βs m) ^ DE)
    (t5 : 2 * R + 1 < (F.side (m + 1) : ℕ))
    (t6 : ((2 * R : ℕ) : ℝ) ≤ Real.log (F.βs (m + 1)) ^ D₀)
    (t7 : Real.log (F.βs m) ^ D ≤ Real.log (F.βs (m + 1)) ^ D₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (t8 : (F.βs m / F.βs (m + 1)) ^ ((1 : ℝ) / 2) * F.βs (m + 1) ^ (-D₀) < δ)
    (t9 : Real.log (F.βs m) ^ D + δ ≤ Real.log (F.βs m) ^ DE) :
    ‖PsiDerivZ F m hm1 W H n P Z A (Fin.cons e₁ tl) (fun i => lieBasis N (as i))‖ₑ ≤
      ENNReal.ofReal Cv + ENNReal.ofReal (k.KA N n K.params.b * F.βs m ^ k.KP *
        (Real.log (F.βs m) ^ D + 1) ^ (n + 3) * (δ + decay k.κ ((R : ℝ) - 1) (F.βs m))) := by
  obtain ⟨hβ3, hββ⟩ := beta_ge hm1
  have hβ0 : 0 < F.βs m := by linarith
  have hβ'0 : 0 < F.βs (m + 1) := by linarith
  set Lb := Real.log (F.βs m) with hLb
  have hL0 : 0 ≤ Lb := Real.log_nonneg (by linarith)
  have hLD : 0 ≤ Lb ^ D := Real.rpow_nonneg hL0 _
  set o' := e₁.1 with ho'
  set o : Pt (Torus (F.side (m + 1))) := proj (F.side (m + 1)) o' with ho
  set T : Field (Torus (F.side (m + 1))) (Lie N) := cubeVal o' R A with hTdef
  have hT : ∀ e, ‖T e‖ ≤ Lb ^ D := norm_cubeVal_le o' R hA hLD
  have hR2 : 2 * R < (F.side (m + 1) : ℕ) := by omega
  -- the event of l.smallball
  have hκ1 : (F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hβ'0.le hβ0.le) ((div_le_one hβ0).2 hββ) (by norm_num)
  have hBSB : ∀ e, LinkOfCubeSideT (o - proj (F.side (m + 1)) (fun _ => (R : ℤ))) (2 * R) e →
      ‖(F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • T e‖ ≤ Real.log (F.βs (m + 1)) ^ D₀ := by
    intro e _
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hβ'0.le hβ0.le) _)]
    calc (F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) * ‖T e‖ ≤ 1 * Lb ^ D :=
          mul_le_mul hκ1 (hT e) (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact t7
  have hPE := hSB _ (2 * R) t6 _ hBSB
  set E := {U : Field (Torus (F.side (m + 1))) (SU N) | ∃ g : Gauge (Torus (F.side (m + 1))) N,
    ∀ e, LinkOfCubeSideT (o - proj (F.side (m + 1)) (fun _ => (R : ℤ))) (2 * R) e →
      absSU (gaugeAct g U e) < c₁ ∧
        ‖F.βs (m + 1) ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U e) -
          (F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • T e‖ ≤ F.βs (m + 1) ^ (-D₀)} with hE
  have hEgood : ∀ U ∈ E, ∃ g, U ∈ goodFields c₁ (F.βs m ^ ((1 : ℝ) / 2)) δ o R T g :=
    fun U hU => smallBall_good hβ0 hβ'0 t8 rfl hU
  have hPE' : ENNReal.ofReal (Real.exp (-(Lb ^ DE))) ≤ F.law (m + 1) hm1 E := by
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) hPE
    have h0 : 0 ≤ Real.log (F.βs (m + 1)) := Real.log_nonneg (by linarith)
    have h1 : Real.log (F.βs (m + 1)) ≤ Lb := Real.log_le_log hβ'0 hββ
    have := Real.rpow_le_rpow h0 h1 (by linarith : (0 : ℝ) ≤ DE)
    linarith
  -- the event setting
  obtain ⟨S, hSo, hSR, hclose⟩ := exists_setting F m hm1 hc₁ χ₀ hDE X₀ hX₀ o R hR t3 t4 t5 T hT t9
    hβ0 E hEgood hPE'
  -- l.onevent with p = 1
  have hes : ∀ i, InCube o' S.RY ((Fin.cons e₁ tl : Fin (j' + 1) → Link ℤ) i).1 ∧
      InCube o' S.RY ((Fin.cons e₁ tl : Fin (j' + 1) → Link ℤ) i).tgt ∧
      (pdist ((Fin.cons e₁ tl : Fin (j' + 1) → Link ℤ) i).1 o' : ℝ) ≤ Lb ^ 4 := by
    intro i
    have hd : pdist ((Fin.cons e₁ tl : Fin (j' + 1) → Link ℤ) i).1 o' ≤ ρ₀ := by
      rw [YMFlow.Lib.LatticeSym.pdist_comm']
      have := YMFlow.Lib.Misc.ldist_le_diam (Fin.cons e₁ tl : Fin (j' + 1) → Link ℤ) 0 i
      simp only [Fin.cons_zero] at this
      exact this.trans hdiam
    rw [hSR]
    obtain ⟨h1, h2⟩ := inCube_of_pdist (o' := o') (R := R)
      (g := (Fin.cons e₁ tl : Fin (j' + 1) → Link ℤ) i) (by omega)
    exact ⟨h1, h2, le_trans (by exact_mod_cast hd) t1⟩
  obtain ⟨hmeas, hnorm⟩ := hOE S o' hSo.symm _ hes
  -- the first moment
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law F (m + 1) hm1
  have hU : F.law (m + 1) hm1 S.𝒰 ≠ 0 := by
    intro h0
    have := S.prob
    rw [h0, ENNReal.toReal_zero] at this
    linarith [Real.exp_pos (-(Real.log (F.βs m) ^ DE))]
  obtain ⟨V, hV, hVle⟩ := exists_pick _ S.𝒰 hU _ hmeas hnorm
  -- the variation
  set B' := cubeLift o' S.RY (S.Bfld V) with hB'
  have hcube : ∀ f : Link ℤ, InCube o' R f.1 → InCube o' R f.tgt → ‖B' f - A f‖ < δ := by
    intro f h1 h2
    have hv : B' f = S.Bfld V (projLink (F.side (m + 1)) f) := by
      rw [hB', hSR]; unfold cubeLift; rw [if_pos ⟨h1, h2⟩]
    rw [hv, ← cubeVal_projLink (L := F.side (m + 1)) hR2 A h1 h2]
    exact hclose V hV _ (linkOfCubeT_projLink h1 h2)
  have hB'M : ∀ f, ‖B' f‖ ≤ Lb ^ D + 1 := by
    intro f
    by_cases h : InCube o' R f.1 ∧ InCube o' R f.tgt
    · have := hcube f h.1 h.2
      have := norm_le_insert' (B' f) (A f)
      linarith [hA f]
    · have : B' f = 0 := by rw [hB', hSR]; unfold cubeLift; rw [if_neg h]
      rw [this, norm_zero]; linarith
  have hAM : ∀ f, ‖A f‖ ≤ Lb ^ D + 1 := fun f => by linarith [hA f]
  have hBB : ∀ f, (ldist e₁ f : ℝ) < (R : ℝ) - 1 → ‖A f - B' f‖ ≤ δ := by
    intro f hf
    have hp : pdist f.1 o' + 1 ≤ R := by
      have h' : (ldist e₁ f : ℝ) + 1 < (R : ℝ) := by linarith
      have h'' : ldist e₁ f + 1 < R := by exact_mod_cast h'
      have h3 : pdist f.1 o' = ldist e₁ f := by rw [YMFlow.Lib.LatticeSym.pdist_comm']; rfl
      rw [h3]
      omega
    obtain ⟨h1, h2⟩ := inCube_of_pdist hp
    rw [norm_sub_rev]
    exact (hcube f h1 h2).le
  have hlip := psi_lip k hy (M := Lb ^ D + 1) (by linarith) hAM hB'M (hAvg A hAM) (hAvg B' hB'M)
    hδ0.le (by have : (1 : ℝ) ≤ R := by exact_mod_cast hR
               linarith) e₁ hBB hj tl (fun i => lieBasis N (as i))
    (fun i => by rw [OrthonormalBasis.norm_eq_one])
  calc ‖PsiDerivZ F m hm1 W H n P Z A (Fin.cons e₁ tl) (fun i => lieBasis N (as i))‖ₑ
      ≤ ‖PsiDerivZ F m hm1 W H n P Z B' (Fin.cons e₁ tl) (fun i => lieBasis N (as i))‖ₑ +
        ‖PsiDerivZ F m hm1 W H n P Z A (Fin.cons e₁ tl) (fun i => lieBasis N (as i)) -
          PsiDerivZ F m hm1 W H n P Z B' (Fin.cons e₁ tl) (fun i => lieBasis N (as i))‖ₑ := by
        refine le_trans (le_of_eq ?_) (enorm_add_le _ _)
        congr 1; ring
    _ ≤ _ := add_le_add hVle hlip

end YMFlow.M2.Proofs.Comparison
