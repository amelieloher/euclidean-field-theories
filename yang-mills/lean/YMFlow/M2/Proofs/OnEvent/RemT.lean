module

public import YMFlow.Lib.Gaussian.PJ2
public import YMFlow.M2.Proofs.OnEvent.GeoEv
public import YMFlow.M2.Proofs.OnEvent.Dict
public import YMFlow.M2.Proofs.OnEvent.PolyT
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.Resolvent.Resolvent08
public import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Misc.Misc01

/-!
# OnEvent: the derivatives of `E[𝓡(JB+Z)]` on the event, on the torus and on `ℤ⁴` (09:322-334)

* `rem_torus_le`: the derivatives of `𝓡` on the torus are bounded (x.remainder, periodisation);
* `rem_BD`: the same in the Gaussian coordinates;
* `rem_main`: the Gaussian integral of the derivatives on the torus is the sum `Σ' remGaussTerm`, up to any power.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2 ProbabilityTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- The terms of `𝓡` depend on finitely many links. -/
theorem rem_fin (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ} (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c Cj) (t : F.RemIdx m q) :
    ∃ X : Finset (Link ℤ), DependsOn (F.remTerm m hm q W t) (X : Set (Link ℤ)) := by
  obtain ⟨g, hg, -, hX, -⟩ := hR.1 q c Cj F m hm W
  obtain ⟨X, hX, -⟩ := hX t
  refine ⟨X, fun A A' h => ?_⟩
  rw [hg, hg]
  refine @hX _ _ fun e he => ?_
  show expSU _ = expSU _
  rw [Pi.smul_apply, Pi.smul_apply, h e he]

theorem norm_basis (a : LieIdx N) : ‖lieBasis N a‖ ≤ 1 := ((lieBasis N).orthonormal.1 a).le

theorem rem_per (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ} (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c Cj) {j : ℕ} (hj : j < 6) (A : Field (Torus (F.side m)) (Lie N))
    (Xs : Fin (j + 1) → Lie N) (e : Link ℤ) (e'' : Fin j → Link (Torus (F.side m))) :
    dirDeriv (remainderR F m hm W) A (Fin.cons (projLink (F.side m) e) e'') Xs =
      ∑' fs : (i : Fin j) → {f : Link ℤ // projLink (F.side m) f = e'' i},
        ∑' t, dirDeriv (F.remTerm m hm q W t) (periodic (F.side m) A) (Fin.cons e fun i => (fs i).1) Xs :=
  ((hR.2.2.2.2.2.2.2 q c Cj F m hm W A).2 j hj e e'' Xs).2.2

theorem rem_contDiff (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ} (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c Cj) : ContDiff ℝ 3 (remainderR F m hm W) :=
  (YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hR.2.2.2.2.2.2.2 q c Cj F m hm W 0).1).of_le (by norm_num)

/-- The derivatives of `𝓡` on the torus are bounded. -/
theorem rem_torus_le {c₀ C₀ : ℝ} (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ} (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c Cj) (hr : EveryFieldFam c₀ C₀ (F.βs m) (F.remTerm m hm q W))
    (hM : 0 ≤ C₀ * F.βs m ^ C₀) {j : ℕ} (hj : j < 6) (A : Field (Torus (F.side m)) (Lie N))
    (es : Fin (j + 1) → Link (Torus (F.side m))) (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    |dirDeriv (remainderR F m hm W) A es Xs| ≤ efb c₀ C₀ (F.βs m) 0 := by
  classical
  have hM0 : 0 ≤ efb c₀ C₀ (F.βs m) 0 := mul_nonneg hM (Real.exp_pos _).le
  obtain ⟨e, he⟩ : ∃ e : Link ℤ, projLink (F.side m) e = es 0 := ⟨liftLink (es 0), projLink_liftLink (es 0)⟩
  have h := periodic_sum hr hM0 hj Xs hX A e (rem_per hR F hm W hj A Xs e) fun e'' => if e'' = Fin.tail es then 1 else 0
  rw [Finset.sum_eq_single (Fin.tail es) (fun b _ hb => by rw [if_neg hb, zero_mul]) (by simp), if_pos rfl, one_mul, he,
    Fin.cons_self_tail] at h
  rw [h]
  refine (tsum_bound hM0 ((ENNReal.tsum_le_tsum fun p => ?_).trans (tsum_all_le hr (periodic (F.side m) A) e hj Xs hX))).2
  rw [enorm_mul]
  refine (mul_le_mul_left ?_ _).trans (one_mul _).le
  split_ifs <;> simp

theorem rem_BD {c₀ C₀ : ℝ} (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ} (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c Cj) (hr : EveryFieldFam c₀ C₀ (F.βs m) (F.remTerm m hm q W))
    (hM : 0 ≤ C₀ * F.βs m ^ C₀) (A : Field (Torus (F.side m)) (Lie N)) :
    BD 3 fun x : EuclideanSpace ℝ (Link (Torus (F.side m)) × LieIdx N) => remainderR F m hm W (A + fieldOfCoord x) :=
  bd_of_dirDeriv (k := 3) (rem_contDiff hR F hm W) (mul_nonneg hM (Real.exp_pos _).le) (fun j h1 h3 A es as => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact rem_torus_le hR F hm W hr hM (by omega) A es _ fun i => norm_basis _) A

theorem rem_integrable {c₀ C₀ : ℝ} (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ} (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c Cj) (hr : EveryFieldFam c₀ C₀ (F.βs m) (F.remTerm m hm q W))
    (hM : 0 ≤ C₀ * F.βs m ^ C₀) {j : ℕ} (hj : j < 3) (A : Field (Torus (F.side m)) (Lie N))
    (es : Fin (j + 1) → Link (Torus (F.side m))) (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1)
    (μ : Measure (EuclideanSpace ℝ (Link (Torus (F.side m)) × LieIdx N))) [IsProbabilityMeasure μ] :
    Integrable (fun x => dirDeriv (remainderR F m hm W) (A + fieldOfCoord x) es Xs) μ := by
  have hc : ContDiff ℝ (j + 1 : ℕ) (remainderR F m hm W) := (rem_contDiff hR F hm W).of_le (by exact_mod_cast hj)
  have hcont : Continuous fun x : EuclideanSpace ℝ (Link (Torus (F.side m)) × LieIdx N) =>
      dirDeriv (remainderR F m hm W) (A + fieldOfCoord x) es Xs := by
    have he : (fun x : EuclideanSpace ℝ (Link (Torus (F.side m)) × LieIdx N) =>
        dirDeriv (remainderR F m hm W) (A + fieldOfCoord x) es Xs) = fun x =>
        iteratedFDeriv ℝ (j + 1) (remainderR F m hm W) (A + focL (F.side m) N x) fun i => atLink (es i) (Xs i) := by
      funext x
      rw [← focL_apply, dirDeriv_eq_itD hc.contDiffAt, itD_ofFn _ hc.contDiffAt]
    rw [he]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => Field (Torus (F.side m)) (Lie N)) ℝ
      fun i => atLink (es i) (Xs i)).continuous.comp ((hc.continuous_iteratedFDeriv le_rfl).comp
        (continuous_const.add (focL (F.side m) N).continuous))
  exact Integrable.of_bound hcont.aestronglyMeasurable _ (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact rem_torus_le hR F hm W hr hM (by omega) _ es Xs hX)

/-- **The derivatives of `E[𝓡(JB+Z)]` on the event**: the torus against `ℤ⁴`. -/
theorem rem_main (hR : Remainder.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) (hGA : GaussAverage.PartAvg N ε K)
    (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) {u : ℝ} (CW : ℝ) (CR : ℝ → ℝ → ℝ) (hc : 0 < c) {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}
    (hD6 : 6 ≤ D) (M : ℝ) : ∃ l₀ A : ℝ, 0 ≤ A ∧
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR → ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
    l₀ ≤ Real.log (F.βs m) → ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
    IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params)) →
    ∀ o : Pt ℤ, proj (F.side (m + 1)) o = S.o → ∀ j < 3, ∀ es : Fin (j + 1) → Link ℤ,
    (∀ i, (pdist (es i).1 o : ℝ) ≤ Real.log (F.βs m) ^ 4) →
    (stepMatT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel).PosDef →
    ∀ (V : F.Coarse m) (as : Fin (j + 1) → LieIdx N),
    |∫ x, ddL (covMatT (N := N) (gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel))
          (tauT (TbT K.params (F.side (m + 1)) (F.side m))) (fun x => remainderR F m hm1.prev (W F m hm1.prev)
            (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V) + fieldOfCoord x))
          (wL (fun i => projLink (F.side (m + 1)) (es i)) as) x ∂(multivariateGaussian 0 (covMatT (N := N)
            (gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel))) -
        ∑' p : F.RemIdx m q × (Fin (j + 1) → Link ℤ), remGaussTerm F m hm1.prev (W F m hm1.prev) P Z
          ((W F m hm1.prev 0).kernel.jmap K.params) (cubeLift o S.RY (S.Bfld V)) es (fun i => lieBasis N (as i)) p.1 p.2| ≤
      A * F.βs m ^ (-M) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hEF⟩ := hR.2.2.2.2.2.2.1 q c Cj
  obtain ⟨η, hη, hη1, hcl⟩ := YMFlow.Lib.Resolvent.exists_class (N := N) hc Cj CW
  obtain ⟨a, C, ha, hB⟩ := hFl η (c / 2) hη hη1 (half_pos hc)
  obtain ⟨CA, hGA⟩ := hGA c Cj q u CW CR D (by linarith) 1 one_pos
  have hsm := fun j => sm_gauss hc₀ (half_pos ha) C₀ C D (Fintype.card (LieIdx N)) (by linarith) j
  choose A hA0 hA using fun j => hsm j M
  refine ⟨max 12 (2 * (K.b : ℝ)), ∑ j ∈ range 3, A j, Finset.sum_nonneg fun j _ => hA0 j, ?_⟩
  intro W hW F m hm1 S hl Ω₀ _ P Z hZ o ho j hj es hes hM V as
  have hP := YMFlow.Lib.Gaussian.isProb_of_field hZ
  have hβ3 := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hb0 : 0 < K.params.b := by have := K.three_le_b; show 0 < K.b; omega
  have hcl' := hcl (W F m hm1.prev 0).toLocalTerms (hW.2.2.1 F m hm1.prev)
  have hker := kerDec_of_body ha hcl'.2.1 (hB _ hcl') (F.side_succ hm1)
  have hM0 : 0 ≤ C₀ * F.βs m ^ C₀ := by positivity
  have hl12 : 12 ≤ Real.log (F.βs m) := (le_max_left _ _).trans hl
  have hlo : Real.log (F.βs m) ^ (6 : ℕ) ≤ 2 * (S.RY : ℝ) + 1 := S.RY_lo
  have hBz : ∀ g, ¬ LinkOfCubeT (proj (F.side (m + 1)) o) S.RY g → S.Bfld V g = 0 := fun g hg => by
    rw [ho] at hg
    exact if_neg fun h => hg h.2
  have hgeo := geo_of (N := N) (Lf := F.side m) hl12 hb0 ((le_max_right _ _).trans hl) (F.side_succ hm1) hlo S.RY_side
    hes hBz (Real.rpow_nonneg (by linarith) D) (YMFlow.Lib.Graphs.norm_Bfld_le S V)
  have hbas : ∀ i, ‖lieBasis N (as i)‖ ≤ 1 := fun i => norm_basis _
  have hBl := cubeLift_le o S.RY (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (F.βs m)) D)
    (YMFlow.Lib.Graphs.norm_Bfld_le S V)
  have hsum := (((hGA W hW F m hm1).2 Ω₀ P Z hZ).1 _ hBl).2.2 j (mem_range.2 hj) es fun i => lieBasis N (as i)
  have hmain := gauss_sum hker (YMFlow.Lib.Resolvent.covPSDT_gammaT (N := N) _ _ _ _ hM) (hEF F m hm1.prev _) hM0
    (rem_fin hR F hm1.prev _) hZ (by omega) hbas hgeo (RT := remainderR F m hm1.prev (W F m hm1.prev))
    (fun A e e'' => rem_per hR F hm1.prev _ (by omega) A _ e e'')
    (fun e' => rem_integrable hR F hm1.prev _ (hEF F m hm1.prev _) hM0 hj _ e' _ hbas _) hsum.2.1.of_abs
  have hj3 : ContDiff ℝ (j + 1 : ℕ) (remainderR F m hm1.prev (W F m hm1.prev)) :=
    (rem_contDiff hR F hm1.prev _).of_le (by exact_mod_cast hj)
  have hdd := fun x => ddL_eq_sum (stepRel_torus K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel hM) hj3
    (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V))
    (fun i => (projLink (F.side (m + 1)) (es i), as i)) x
  simp only [wL, hdd]
  refine hmain.trans ((?_ : _ ≤ _).trans (((le_abs_self _).trans (hA j (F.βs m) hβ3)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := A) (fun j _ => hA0 j) (mem_range.2 hj)) (by positivity))))
  have hC := hker.C_nonneg
  have hLam := Lib.Misc.S_nonneg (a / 2)
  exact add_le_add (mul_le_mul_of_nonneg_left (eL_mono j hM0 hC (Nat.cast_nonneg _) (card_nearT _ _ (by linarith)))
    (mul_nonneg hC hLam)) le_rfl

end YMFlow.M2.Proofs.OnEvent
