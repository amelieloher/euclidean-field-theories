module

public import SigmaModel.Proofs.Obs.Isometry.CorrectedFamily
public import SigmaModel.Proofs.Obs.Isometry.RootDifference
public import SigmaModel.Proofs.Obs.Isometry.RootSymmetry
public import SigmaModel.Proofs.Obs.Isometry.Rows

/-!
# Common roots of the corrected lifts and their differences (Isometry,
L935–L937, L996–L1000, L6816–L6821).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsFold ObsEdgeLift

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

theorem tall_gram_of_square {ε β : EdgeCoef} {a M c₀ : ℝ}
    (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hε : ε.DistLe 0 a M)
    (hs : ∀ z i j, ε (-z) j i = ε z i j)
    (hq : coefMul ε ε = β - edgeScalar c₀) :
    kerMul (kerT (tall c₀ (edgeKer ε))) (tall c₀ (edgeKer ε)) = edgeKer β := by
  rw [tall_gram hc₀ (kernel_abs ha hε), (coef_symm_iff ε).mp hs, ← edgeKer_mul, hq]
  have he : edgeKer (β - edgeScalar c₀) = edgeKer β - edgeKer (edgeScalar c₀) := rfl
  rw [he, edgeKer_scalar]
  abel

theorem tall_gram_initial {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    (tall c₀ (edgeKer (edgeScalar √(1 - c₀))))ᵀ ⬝
      tall c₀ (edgeKer (edgeScalar √(1 - c₀))) = kerOne := by
  have h := abs_smul (absBound_one (X := EdgeOf Lattice)) (√(1 - c₀))
  rw [← edgeKer_scalar] at h
  rw [tall_gram hc₀ h, edgeKer_scalar]
  have he : (kerT (√(1 - c₀) • (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ))) =
      √(1 - c₀) • kerOne := by
    funext x y
    exact congrArg (√(1 - c₀) * ·) (congrFun (congrFun transpose_one x) y)
  rw [he, kernel_smul_mul, kernel_mul_smul, kerMul_one_left, smul_smul, ← pow_two,
    Real.sq_sqrt (sub_nonneg.mpr hc₁)]
  funext x y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem root_form_from_tall {ε β κ₀ : EdgeCoef} {κ : Lattice → ℝ} {c₀ a M B : ℝ}
    (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hε : ε.DistLe 0 a M) (hβ : κ₀.DistLe 0 a B)
    (hgram : (tall c₀ (edgeKer ε))ᵀ ⬝ tall c₀ (edgeKer ε) = edgeKer β)
    (hgrad : edgeKer β ⬝ gradKer unitStep = edgeKer κ₀ ⬝ gradKer unitStep)
    (hform : formOfEdge κ₀ = κ) :
    ∀ x z, c₀ * kerMul (kerT (gradKer unitStep)) (gradKer unitStep) x z +
      kerMul (kerT (kerMul (edgeKer ε) (gradKer unitStep)))
        (kerMul (edgeKer ε) (gradKer unitStep)) x z = convKer κ x z := by
  intro x z
  let D := gradKer unitStep
  let E := edgeKer ε
  let A := tall c₀ E
  have hE := kernel_abs ha hε
  have hA := tall_abs c₀ hE
  have hD := ObsTorus.grad_abs
  have hrows (i : Fin 2) :
      AbsBound (fun e y => rowKer unitStep c₀ E (i, e) y) := by
    by_cases hi : i = 0
    · simp only [rowKer, hi, ite_true]
      change AbsBound (√c₀ • D)
      exact abs_smul hD (√c₀)
    · simpa only [rowKer, hi, ite_false] using (hE.mul hD).2
  have he : ((A ⬝ D)ᵀ ⬝ (A ⬝ D)) = convKer κ := by
    rw [gram_product hA hD]
    change Dᵀ ⬝ ((Aᵀ ⬝ A) ⬝ D) = _
    rw [hgram, hgrad, edge_form_identity (kernel_abs ha hβ), hform]
  rw [← row_tall, gram_finite_rows hrows, Fin.sum_univ_two] at he
  change (√c₀ • D)ᵀ ⬝ (√c₀ • D) + (E ⬝ D)ᵀ ⬝ (E ⬝ D) = _ at he
  have ht : (kerT (√c₀ • D)) = √c₀ • kerT D := rfl
  rw [ht, kernel_smul_mul, kernel_mul_smul, smul_smul, ← pow_two] at he
  rw [Real.sq_sqrt hc₀] at he
  exact congrFun (congrFun he x) z

structure RootFamily {F : FormClass} {p : PreliminaryFamily F} {lam : ℝ}
    (q : CorrectedFamily p lam) where
  root : (Lattice → ℝ) → EdgeCoef
  c₀ : ℝ
  c : ℝ
  B : ℝ
  c₀_pos : 0 < c₀
  c₀_lt : c₀ < 1
  c_pos : 0 < c
  B_pos : 0 < B
  data : ∀ κ, IsForm F κ → (root κ).IsRoot κ c₀ c B
  swap : ∀ κ, IsForm F κ → root (fun z => κ (swapAxes z)) = (root κ).swap
  diff : ∀ κ κ' t, IsForm F κ → IsForm F κ' → FormDistLe κ κ' F.rate t →
    (root κ).DistLe (root κ') c (B * t)
  first : (edgeScalar √(1 - c₀)).IsRoot laplaceForm c₀ c B
  gram : ∀ κ, IsForm F κ →
    (tall c₀ (edgeKer (root κ)))ᵀ ⬝ tall c₀ (edgeKer (root κ)) = edgeKer (q.β κ)

theorem exists_root_family {F : FormClass} {p : PreliminaryFamily F} {lam : ℝ}
    (q : CorrectedFamily p lam) : Nonempty (RootFamily q) := by
  let c₀ := min (1 / 2) (q.γ / 2)
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (half_pos q.γ_pos)
  have hc₁ : c₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcγ : c₀ ≤ q.γ / 2 := min_le_right _ _
  let A (κ : Lattice → ℝ) := q.β κ - edgeScalar c₀
  let M := q.M + 2 * c₀
  have hM : 0 < M := add_pos q.M_pos (by positivity)
  have hA κ (hk : IsForm F κ) : (A κ).DistLe 0 q.a M := by
    have he := dist_add (q.bound κ hk) (dist_smul (scalar_bound c₀ q.a) (-1))
    simpa only [A, M, neg_one_smul, ← sub_eq_add_neg, smul_zero, add_zero, abs_neg,
      abs_one, one_mul, abs_of_pos hc₀] using he
  have hs κ (hk : IsForm F κ) : ∀ z i j, A κ (-z) j i = A κ z i j := by
    intro z i j
    simp [A, edgeScalar, q.symm κ hk, eq_comm (a := i)]
  have hswap κ (hk : IsForm F κ) : A (fun z => κ (swapAxes z)) = (A κ).swap := by
    funext z i j
    have hh := congrFun (congrFun (congrFun (q.swap κ hk) z) i) j
    simp only [A, Pi.sub_apply, EdgeCoef.swap] at hh ⊢
    rw [hh]
    simp [edgeScalar, swapAxes_eq_zero, show (1 - i : Fin 2) = 1 - j ↔ i = j by
      fin_cases i <;> fin_cases j <;> decide]
  have ht κ (hk : IsForm F κ) : (A κ).IsTurnInvariant := by
    rw [← fixed_iff_turn]
    have he : rotate (edgeScalar c₀) = edgeScalar c₀ := (fixed_iff_turn _).mpr (scalar_turn c₀)
    have he' : rotate (q.β κ) = q.β κ := (fixed_iff_turn _).mpr (q.turn κ hk)
    have hsub (U V : EdgeCoef) : rotate (U - V) = rotate U - rotate V := by
      funext z i j
      simp only [rotate, Pi.sub_apply]
      ring
    change rotate (q.β κ - edgeScalar c₀) = q.β κ - edgeScalar c₀
    rw [hsub, he', he]
  have hpos κ (hk : IsForm F κ) :
      ∀ r : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol (A κ) (realMomentum r)) (q.γ / 2) := by
    intro r v
    have h := q.coercive κ hk r v
    change _ ≤ Bg.Resolvent.reQuad (edgeSymbol (q.β κ - edgeScalar c₀) (realMomentum r)) v
    rw [edgeSymbol_sub q.a_pos (q.bound κ hk) (scalar_bound c₀ q.a) _
      (real_mem_strip (half_pos q.a_pos) r), edgeSymbol_scalar]
    change q.γ / 2 * Bg.Resolvent.sqNorm v ≤
      Bg.Resolvent.reQuad (edgeSymbol (q.β κ) (realMomentum r) - (c₀ : ℂ) • 1) v
    rw [sub_eq_add_neg, ← neg_smul, Bg.Resolvent.reQuad_add]
    have he : -(c₀ : ℂ) = ((-c₀ : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Bg.Resolvent.reQuad_smul_one]
    change q.γ * Bg.Resolvent.sqNorm v ≤ Bg.Resolvent.reQuad _ v at h
    have hn : 0 ≤ Bg.Resolvent.sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [h, mul_le_mul_of_nonneg_right hcγ hn]
  obtain ⟨b, C, hb, hC, hroot⟩ :=
    positiveRoot_properties q.a M (q.γ / 2) q.a_pos hM (half_pos q.γ_pos)
  obtain ⟨b', K, hb', hK, hdiff⟩ :=
    positiveRoot_difference q.a M (q.γ / 2) q.a_pos hM (half_pos q.γ_pos)
  let c := min b (min b' p.c)
  let B := max 2 (max C (K * q.K))
  have hc : 0 < c := lt_min hb (lt_min hb' p.c_pos)
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  let root (κ : Lattice → ℝ) := positiveRoot (A κ)
  have hR κ (hk : IsForm F κ) := hroot (A κ) (hA κ hk) (hs κ hk) (hpos κ hk)
  have hRb κ (hk : IsForm F κ) : (root κ).DistLe 0 c B :=
    dist_mono (hR κ hk).1 (min_le_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hgram κ (hk : IsForm F κ) :
      (tall c₀ (edgeKer (root κ)))ᵀ ⬝ tall c₀ (edgeKer (root κ)) = edgeKer (q.β κ) :=
    tall_gram_of_square hb.le hc₀.le (hR κ hk).1 (hR κ hk).2.1 (hR κ hk).2.2.1
  refine ⟨⟨root, c₀, c, B, hc₀, hc₁, hc, hB, ?_, ?_, ?_, ?_, hgram⟩⟩
  · intro κ hk
    have hβ := dist_mono (p.lift κ hk).bound
      ((min_le_right b (min b' p.c)).trans (min_le_right _ _)) le_rfl
    refine ⟨(hR κ hk).2.1, root_form_from_tall hc.le hc₀.le (hRb κ hk) hβ
      (hgram κ hk) (q.gradient κ hk) (p.lift κ hk).form, (hR κ hk).2.2.2,
      hRb κ hk, ?_⟩
    exact positiveRoot_turn q.a_pos hM (half_pos q.γ_pos) hb (hA κ hk)
      (hR κ hk).1 (hs κ hk) (hpos κ hk) (ht κ hk)
  · intro κ hk
    exact positiveRoot_swap q.a_pos hM (half_pos q.γ_pos) hb (hA κ hk)
      (hA _ hk.swap) (hR κ hk).1 (hR _ hk.swap).1 (hs κ hk) (hs _ hk.swap)
      (hpos κ hk) (hpos _ hk.swap) (hswap κ hk)
  · intro κ κ' t hk hk' hd
    have ht₀ : 0 ≤ t := by simpa using hd ∅
    have hAd : (A κ).DistLe (A κ') q.a (q.K * t) := by
      intro S
      simpa only [A, Pi.sub_apply, sub_sub_sub_cancel_right] using q.diff κ κ' t hk hk' hd S
    have h := hdiff (A κ) (A κ') (hA κ hk) (hA κ' hk') (hs κ hk) (hs κ' hk')
      (hpos κ hk) (hpos κ' hk') _ hAd
    apply dist_mono h ((min_le_right _ _).trans (min_le_left _ _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right C (K * q.K)).trans (le_max_right _ _)) ht₀
  · have h := depth_zero_root hc₀ hc₁ c
    exact { h with bound := dist_mono h.bound le_rfl (le_max_left _ _) }

end SigmaModel.ObsIsometry
