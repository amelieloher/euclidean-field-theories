module

public import YMFlow.M2.Proofs.OnEvent.EvAvg
public import YMFlow.M2.Proofs.OnEvent.Asym
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# OnEvent: the derivatives of `H_{m+1}` on the event, assembled (09:336-356)

The constants of l.polynomials and of the Taylor expansion are fixed first; then, for one event, the estimate at each
coarse field is summed up in one function with a small norm. The formal averages enter through a function `T` whose norms
are small powers of `β_m` (`formal_dom`), so no bound at every coarse field is used.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset YMFlow YMFlow.M2 YMFlow.Lib.Poly
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The estimate at one event, from the bounds of l.polynomials. -/
theorem ev_inst (hD : DerivNorm.Stmt N) {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}
    (S : EventSetting F m hm1 c₁ χ₀ D) (hχ : CutoffSpec χ₀) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (hc : 0 < c) (H : HaarChart N)
    (W : Fin (q + 1) → LocalAction N c Cj) (hM : (stepMatT K.params (F.side (m + 1)) (F.side m) (W 0).kernel).PosDef)
    {n : ℕ} {y : ℕ → MvPolynomial (Sl (F.side (m + 1)) (F.side m) N) ℝ} (hy : IsY K W H y)
    {Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ}
    {J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ}
    (hΓ : Γ = gammaT K.params (F.side (m + 1)) (F.side m) (W 0).kernel)
    (hJ : J = jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) {R : Field (Torus (F.side m)) (Lie N) → ℝ}
    {p M Q a ρ δ bp bo t w Z : ℝ} {L : List (Cs (F.side (m + 1)) N)} {T : F.Coarse m → ℝ}
    {Y : Link (Torus (F.side (m + 1))) → Prop} (hp : 1 ≤ p) (hL : L ≠ []) (hL3 : L.length ≤ 3)
    (hM1 : 1 ≤ M) (hQ1 : 1 ≤ Q) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ) (hbp : 0 ≤ bp) (hbo : 0 ≤ bo) (ha : 1 ≤ a)
    (hMa : ((n : ℝ) + 1) * (M * ρ ^ (3 * (n + 2))) ≤ a) (ht : 0 ≤ t) (hw : 0 < w)
    (hint : ∀ L', L'.Sublist L → ∀ V ∈ S.𝒰, AvgIntegrable S (localEval (Q⁻¹ • polL K (F.side m) S.s n L')) V)
    (hpm : ∀ L', L'.Sublist L → AEMeasurable (PhiS S Γ J (torusYj K W H) R n (Q⁻¹ • polL K (F.side m) S.s n L'))
      ((F.law (m + 1) hm1).restrict S.𝒰))
    (hpn : ∀ L', L'.Sublist L → normPU (F.law (m + 1) hm1) S.𝒰 ((2 : ℕ) * p)
      (PhiS S Γ J (torusYj K W H) R n (Q⁻¹ • polL K (F.side m) S.s n L')) ≤ ENNReal.ofReal bp)
    (hTm : AEMeasurable T ((F.law (m + 1) hm1).restrict S.𝒰))
    (hTn : normPU (F.law (m + 1) hm1) S.𝒰 ((4 : ℕ) * p) T ≤ ENNReal.ofReal t)
    (hTa : ∀ V ∈ S.𝒰, ∀ L', L'.Sublist L → ∀ k ≤ n, ∀ j ≤ n, Q * |formalAvgT Γ J (torusYj K W H)
      (localEval (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K (F.side m)) L'))) j (S.Bfld V)| ≤ a + |T V|)
    (hcov : ∀ V ∈ S.𝒰, ∀ L', L'.Sublist L → ∀ k ≤ n,
        GaussCovDomain Γ (fun Z => localEval (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K (F.side m)) L'))
          (applyJT J (S.Bfld V) + Z) (S.Bfld V)) (fun Z => R (applyJT J (S.Bfld V) + Z)) ∧
        |gaussCovT Γ (fun Z => localEval (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K (F.side m)) L'))
          (applyJT J (S.Bfld V) + Z) (S.Bfld V)) (fun Z => R (applyJT J (S.Bfld V) + Z))| ≤ δ)
    (hone : AEMeasurable (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) ((F.law (m + 1) hm1).restrict S.𝒰) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 ((2 : ℕ) * p) (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) ≤ ENNReal.ofReal bo)
    (hmom : ∀ V ∈ S.𝒰, ∀ L', L'.Sublist L → AvgIntegrable S (localEval (polL K (F.side m) S.s n L')) V →
      |momS S Y V L' - S.avg (localEval (polL K (F.side m) S.s n L')) V| ≤ M * ρ ^ (3 * (n + 2)) * S.s ^ (n + 1) +
          M * F.βs m ^ 3 * (1 - S.avg (fun _ _ => (1 : ℝ)) V) ∧
      |S.avg (localEval (polL K (F.side m) S.s n L')) V| ≤ ((n : ℝ) + 1) * (M * ρ ^ (3 * (n + 2))))
    (hE1 : M * ρ ^ (3 * (n + 2)) * S.s ^ (n + 1) ≤ 1) (hδ1 : ((n : ℝ) + 1) * (Q * δ) ≤ 1)
    (hBD : ∀ V ∈ S.𝒰, BD 3 fun x => R (applyJT J (S.Bfld V) + fieldOfCoord x))
    (hZ : (errA n S.s 1 (M * ρ ^ (3 * (n + 2)) * S.s ^ (n + 1)) (((n : ℝ) + 1) * (Q * δ)) + facA n 1 * w / 2) *
      (a + t) ^ 4 + facA n 1 / (2 * w) * ((M * F.βs m ^ 3) ^ 3 * bo + 8 * (Q * bp)) ^ 2 ≤ Z) :
    ∃ G : F.Coarse m → ℝ, AEMeasurable G ((F.law (m + 1) hm1).restrict S.𝒰) ∧ (∀ V ∈ S.𝒰,
      |kapL L (momS S Y V) - (Tform (stepRel_torus K.params (F.side (m + 1)) (F.side m) (W 0).kernel hM)
          y S.s n L (S.Bfld V) + ∫ x, ddL (covMatT (N := N) Γ) (tauT (TbT K.params (F.side (m + 1)) (F.side m)))
            (fun x => R (applyJT J (S.Bfld V) + fieldOfCoord x)) L x
              ∂(multivariateGaussian 0 (covMatT (N := N) Γ)))| ≤ G V) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 p G ≤ ENNReal.ofReal Z := by
  classical
  have hs := YMFlow.Lib.Graphs.s_pos S
  have hβ : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  obtain ⟨E, hEd⟩ : ∃ E, E = M * ρ ^ (3 * (n + 2)) * S.s ^ (n + 1) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hEd]; positivity
  rw [← hEd] at hZ hE1
  set I := L.sublists.toFinset with hId
  have hmemI : ∀ L', L' ∈ I ↔ L'.Sublist L := fun L' => by rw [hId, List.mem_toFinset, List.mem_sublists]
  have hcard : (I.card : ℝ) ≤ 8 := by
    have h1 : I.card ≤ 8 := (List.toFinset_card_le _).trans (by
      rw [List.length_sublists]
      exact (Nat.pow_le_pow_right (by norm_num) hL3).trans (by norm_num))
    exact_mod_cast h1
  obtain ⟨hU0, hUT⟩ := event_ne_zero S
  set Φ := fun L' => PhiS S Γ J (torusYj K W H) R n (Q⁻¹ • polL K (F.side m) S.s n L') with hΦ
  set Φ₀ := fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1 with hΦ₀
  set X := fun V => (M * F.βs m ^ 3) ^ 3 * |Φ₀ V| + ∑ L' ∈ I, Q * |Φ L' V| with hX
  have hX0 : ∀ V, 0 ≤ X V := fun V => by positivity
  have hXm : AEMeasurable X ((F.law (m + 1) hm1).restrict S.𝒰) := ((hone.1.norm).const_mul _).add
    (Finset.aemeasurable_fun_sum I fun L' hL' => ((hpm L' ((hmemI L').1 hL')).norm).const_mul Q)
  have hXn : normPU (F.law (m + 1) hm1) S.𝒰 ((2 : ℕ) * p) X ≤
      ENNReal.ofReal ((M * F.βs m ^ 3) ^ 3 * bo + 8 * (Q * bp)) := by
    refine (normPU_dom S.𝒰_meas hU0 hUT (by push_cast; linarith) (Finset.insertNone I) (Φ := fun o => o.elim Φ₀ Φ)
      (k := fun o => o.elim ((M * F.βs m ^ 3) ^ 3) fun _ => Q) (b := fun o => o.elim bo fun _ => bp) (A := 0) le_rfl
      (fun o _ => by cases o <;> simp <;> positivity) (fun o _ => by cases o <;> simp <;> assumption)
      (fun o ho => by
        cases o with
        | none => exact hone.1
        | some i => exact hpm i ((hmemI i).1 (Finset.some_mem_insertNone.1 ho)))
      (fun o ho => by
        cases o with
        | none => exact hone.2
        | some i => exact hpn i ((hmemI i).1 (Finset.some_mem_insertNone.1 ho)))
      fun V _ => by rw [Finset.sum_insertNone, abs_of_nonneg (hX0 V), zero_add]; rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.sum_insertNone, zero_add]
    simp only [Option.elim]
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
  obtain ⟨G, hG1, hG2, hG3⟩ := good_pow S.𝒰_meas hU0 hUT hp (by linarith) ht (by positivity)
    (errA_nonneg hs.le zero_le_one hE0 (by positivity)) (facA_nonneg n 1) hw hTm hXm hTn hXn hZ
  refine ⟨G, hG1, fun V hVU => le_trans ?_ (hG2 V), hG3⟩
  have hx := avg_one_mem hχ S V
  have hP1 : 1 ≤ a + |T V| := by linarith [abs_nonneg (T V)]
  have hQ0 : 0 < Q := by linarith
  subst hΓ hJ
  have hmain := ev_main (K := K) hD H hc W hM (n := n) hy S hχ (Y := Y) (V := V) hL hL3
    (R := R) (P := a + |T V|) (Q := Q) (P₀ := Q⁻¹ * (a + |T V|)) (δ := δ) (E := E) (M := M * F.βs m ^ 3) hP1
    hQ0 hE0 hE1 (one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ (by linarith)))
    (by rw [← mul_assoc, mul_inv_cancel₀ hQ0.ne', one_mul]) hδ1 (hBD V hVU)
    (fun L' hL' => by
      have h1 := hmom V hVU L' hL' (by
        have h2 := (hint L' hL' V hVU).const_mul Q
        refine h2.congr (.of_forall fun x => ?_)
        simp only [localEval_smul, smul_eq_mul]
        rw [mul_left_comm, ← mul_assoc Q, mul_inv_cancel₀ (by linarith), one_mul])
      rw [← hEd] at h1
      exact ⟨h1.1, (h1.2.trans hMa).trans (by linarith [abs_nonneg (T V)])⟩)
    (fun L' hL' k hk j hj => by
      rw [le_inv_mul_iff₀ hQ0]; exact hTa V hVU L' hL' k hk j hj)
    (hcov V hVU) (φ := ∑ L' ∈ I, Q * |Φ L' V|)
    (fun L' hL' => Finset.single_le_sum (f := fun L' => Q * |Φ L' V|)
      (fun _ _ => mul_nonneg (by linarith) (abs_nonneg _)) ((hmemI L').2 hL'))
  have e1 : |Φ₀ V| = 1 - S.avg (fun _ _ => (1 : ℝ)) V := by
    rw [hΦ₀, abs_sub_comm, abs_of_nonneg (by linarith)]
  have e2 : errA n S.s (a + |T V|) E (((n : ℝ) + 1) * (Q * δ)) + facA n (a + |T V|) * |X V| ≤
      errA n S.s 1 E (((n : ℝ) + 1) * (Q * δ)) * (a + |T V|) ^ 4 + facA n 1 * ((a + |T V|) ^ 2 * |X V|) := by
    exact add_le_add (errA_le hs.le hP1 hE0 (by positivity))
      ((mul_le_mul_of_nonneg_right (facA_le n hP1) (abs_nonneg _)).trans_eq (mul_assoc _ _ _))
  refine hmain.trans ((le_of_eq ?_).trans e2)
  rw [abs_of_nonneg (hX0 V), hX]
  beta_reduce
  rw [e1]
  unfold errA facA
  ring

/-- **The derivatives of `H_{m+1}` on the event**, for the orders `n ≤ 2u + 1`. -/
theorem ev_step (hPoly : Polynomials.Stmt N ε K) (hD : DerivNorm.Stmt N) (hV : Vertices.PartTorus K) (hN : 0 < N)
    {c : ℝ} (Cj : ℕ → ℝ) (q : ℕ) {u : ℝ} (CW : ℝ) (CR : ℝ → ℝ → ℝ) (hc : 0 < c) (hu : 1 / 2 ≤ u) (H : HaarChart N)
    (n : ℕ) (hn : (n : ℝ) ≤ 2 * u + 1) {c₁ : ℝ} (hc₁ : LogRadius N c₁) {χ₀ : ℝ → ℝ} (hχ : CutoffSpec χ₀) {D : ℝ}
    (hD6 : 6 ≤ D) {p : ℝ} (hp : 1 ≤ p) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ C₀ C : ℝ, 3 ≤ C₀ ∧ 0 ≤ C ∧ ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR → ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
    C₀ ≤ F.βs m → ∀ (Y : Link (Torus (F.side (m + 1))) → Prop) (L : List (Cs (F.side (m + 1)) N)), L ≠ [] →
    L.length ≤ 3 → (∀ b ∈ L, Y b.1 ∧ InCubeT S.o S.RY b.1.1 ∧ (pdist b.1.1 S.o : ℝ) ≤ Real.log (F.βs m) ^ 4) →
    (∀ V ∈ S.𝒰, ∀ᵐ p ∂(F.condLaw m hm1 V), S.chi p.1 V ≠ 0 → ∀ f, Y f → gaugeAct (S.g V) (Qp F m hm1 p) f =
      K.qLocal (expField (S.s • S.Afld p.1 V)) f) →
    ∀ (hM : (stepMatT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel).PosDef)
      (y : ℕ → MvPolynomial (Sl (F.side (m + 1)) (F.side m) N) ℝ), IsY K (W F m hm1.prev) H y →
    (∀ V ∈ S.𝒰, BD 3 fun x => remainderR F m hm1.prev (W F m hm1.prev)
      (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V) + fieldOfCoord x)) →
    ∃ G : F.Coarse m → ℝ, AEMeasurable G ((F.law (m + 1) hm1).restrict S.𝒰) ∧ (∀ V ∈ S.𝒰,
      |kapL L (momS S Y V) - (Tform (stepRel_torus K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel hM)
          y S.s n L (S.Bfld V) +
        ∫ x, ddL (covMatT (N := N) (gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel))
          (tauT (TbT K.params (F.side (m + 1)) (F.side m))) (fun x => remainderR F m hm1.prev (W F m hm1.prev)
            (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V) + fieldOfCoord x))
          L x ∂(multivariateGaussian 0 (covMatT (N := N)
            (gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel))))| ≤ G V) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 p G ≤
        ENNReal.ofReal (C * F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + ε₁)) := by
  classical
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨η, hη, hη1, hη8⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 8 * η ≤ ε₁ := ⟨min (ε₁ / 8) (1 / 4),
    lt_min (by linarith) (by norm_num), min_le_right _ _, by linarith [min_le_left (ε₁ / 8) (1 / 4)]⟩
  have hp2 : 1 ≤ ((2 : ℕ) : ℝ) * p := by push_cast; linarith
  have hp4 : 1 ≤ ((4 : ℕ) : ℝ) * p := by push_cast; linarith
  obtain ⟨Q, hQ1, hloc⟩ := pol_local hD H n K
  obtain ⟨r, hr, M, hM1, hmom⟩ := moment_avg (K := K) hD H Cj q hc hN hV n
  obtain ⟨Cp₀, hp0⟩ := hPoly.1 c Cj q u CW CR H c₁ hc₁ χ₀ hχ D hD6 1 one_pos (3 * (n + 2))
  obtain ⟨Cp, hp1⟩ := hp0 n _ hp2 η hη
  choose CT hT1 using fun j => hp0 j _ hp4 η hη
  obtain ⟨Cc₀, hc1⟩ := hPoly.2.1 c Cj q u CW CR c₁ hc₁ χ₀ hχ D hD6 1 one_pos (3 * (n + 2))
  obtain ⟨Cc, hc1⟩ := hc1 η hη
  obtain ⟨Co₀, ho1⟩ := hPoly.2.2 c₁ hc₁ χ₀ hχ D hD6
  obtain ⟨Co, ho1⟩ := ho1 _ hp2 (min (u + 1 / 2) (((n : ℝ) + 1) / 2) + 9)
  obtain ⟨R₁, hR1, hr1⟩ := radS_pow_le hD0 (3 * (n + 2)) hη
  obtain ⟨κ, hκ, Ct, hCt3, hnum⟩ := ev_num n hu hη hη1 hr hM1 hQ1 (abs_nonneg Cc) hR1
  obtain ⟨C, hC0, hsum⟩ := ev_sum n hu hη hη8 hκ (M := M) (Q := Q) (t := (8 * ((n : ℝ) + 1)) * (n + 1) *
    (Q * ∑ j ∈ range (n + 1), |CT j|)) (by linarith) (by linarith) (by positivity) (abs_nonneg Co) (abs_nonneg Cp)
  refine ⟨max Ct (max Cp₀ (max Cc₀ Co₀)), C, hCt3.trans (le_max_left _ _), hC0, ?_⟩
  intro W hW F m hm1 S hβ Y L hL hL3 hLY hQae hM' y hy hBD
  have hβ1 := (le_max_left _ _).trans hβ
  have hβ3 : 3 ≤ F.βs m := hCt3.trans hβ1
  have hβ0 : 0 < F.βs m := by linarith
  have hl' : 1 ≤ Real.log (F.βs m) := Lib.Gaussian.one_le_log hβ3
  obtain ⟨hρ1, hρD⟩ := radS_ge (D := D) (β := F.βs m) hD0 hl'
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnum (F.βs m) S.s _ hβ1 rfl hρ1 (hr1 _ hβ3)
  have hadm : AdmissibleCentres S.o S.RY (F.βs m) (L.map fun b => b.1.1).toFinset :=
    admissible_list hL hL3 fun b hb => ⟨(hLY b hb).2.1, (hLY b hb).2.2⟩
  have hs := YMFlow.Lib.Graphs.s_pos S
  have hloc' := fun L' (hL' : L'.Sublist L) => hloc (F.side m) (F.side (m + 1)) (F.side_succ hm1) L'
    (L.map fun b => b.1.1).toFinset (hL'.length_le.trans hL3) fun b hb => List.mem_toFinset.2
      (List.mem_map.2 ⟨b, hL'.subset hb, rfl⟩)
  have hβp : Cp₀ ≤ F.βs m := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβc : Cc₀ ≤ F.βs m := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβo : Co₀ ≤ F.βs m := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  obtain ⟨ho2, ho3, ho4⟩ := ho1 F m hm1 S hβo
  have hpol := fun L' (hL' : L'.Sublist L) => (hp1 W hW F m hm1 S _ _ hβp hadm ((hloc' L' hL').2 S.s hs.le (s_le_one S)).1
    ((hloc' L' hL').2 S.s hs.le (s_le_one S)).2).2.2
  have hcov := fun V (hV' : V ∈ S.𝒰) L' (hL' : L'.Sublist L) k (hk : k ≤ n) => hc1 W hW F m hm1 S _ _ hβc hadm
    ((hloc' L' hL').1 k hk).1 ((hloc' L' hL').1 k hk).2 V hV'
  have hcov' : ∀ {x : ℝ}, x ≤ Cc * F.βs m ^ (-u + η) → x ≤ |Cc| * F.βs m ^ (-u + η) := fun h =>
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  set I := L.sublists.toFinset with hId
  have hmemI : ∀ L', L' ∈ I ↔ L'.Sublist L := fun L' => by rw [hId, List.mem_toFinset, List.mem_sublists]
  obtain ⟨hU0, hUT⟩ := event_ne_zero S
  obtain ⟨T, hT2, hT3, hT4⟩ := formal_dom S.𝒰_meas hU0 hUT hp4 (I ×ˢ range (n + 1)) n (C := fun j => |CT j|)
    (Φ := fun t j => PhiS S (gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
      (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (torusYj K (W F m hm1.prev) H)
      (remainderR F m hm1.prev (W F m hm1.prev)) j (Q⁻¹ • PowerSeries.coeff t.2 (dop (Lhat K (F.side m)) t.1)))
    (fun j => abs_nonneg _) (β := F.βs m) (s := S.s) (u := u) (η := η) (Q := Q) (by linarith) rfl hn (by linarith)
    (fun t ht j _ => by
      have h1 := (hloc' t.1 ((hmemI _).1 (mem_product.1 ht).1)).1 t.2 (Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 ht).2))
      exact (hT1 j W hW F m hm1 S _ _ hβp hadm h1.1 h1.2).2.2.2.1)
    (fun t ht j _ => by
      have h1 := (hloc' t.1 ((hmemI _).1 (mem_product.1 ht).1)).1 t.2 (Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 ht).2))
      exact (hT1 j W hW F m hm1 S _ _ hβp hadm h1.1 h1.2).2.2.2.2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))))
  have hcard : ((I ×ˢ range (n + 1)).card : ℝ) ≤ 8 * ((n : ℝ) + 1) := by
    have h1 : I.card ≤ 8 := (List.toFinset_card_le _).trans (by
      rw [List.length_sublists]
      exact (Nat.pow_le_pow_right (by norm_num) hL3).trans (by norm_num))
    rw [card_product, card_range]
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  have hmom' := fun V (hV' : V ∈ S.𝒰) L' (hL' : L'.Sublist L) (hi : AvgIntegrable S (localEval (polL K (F.side m) S.s n L')) V) =>
    hmom (W F m hm1.prev) hc₁ hχ S hl' n2.1 n2.2 Y V (hQae V hV') (ho2 V hV') L' (hL'.length_le.trans hL3)
      (fun b hb => (hLY b (hL'.subset hb)).1) hi
  refine ev_inst hD S hχ hc H (W F m hm1.prev) hM' hy rfl rfl (M := M) (Q := Q) (a := bigP n M (radS D (F.βs m)))
    (ρ := radS D (F.βs m)) (δ := |Cc| * F.βs m ^ (-u + η)) (w := F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2)))
    (bp := |Cp| * F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + η))
    (bo := |Co| * F.βs m ^ (-(min (u + 1 / 2) (((n : ℝ) + 1) / 2) + 9))) (T := T) hp hL hL3 hM1 hQ1 hρ1
    (by positivity) (by positivity) (by positivity) n5 (by unfold bigP; linarith) (t := (8 * ((n : ℝ) + 1)) * (n + 1) *
    (Q * ∑ j ∈ range (n + 1), |CT j|) * F.βs m ^ η) (by positivity) (by positivity) (fun L' hL' => (hpol L' hL').1)
    (fun L' hL' => (hpol L' hL').2.1) (fun L' hL' => (hpol L' hL').2.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))) hT2
    (hT4.trans (ENNReal.ofReal_le_ofReal (by gcongr))) (fun V hV' L' hL' k hk j hj => ?_)
    (fun V hV' L' hL' k hk => ⟨(hcov V hV' L' hL' k hk).1, hcov' (hcov V hV' L' hL' k hk).2⟩)
    ⟨ho3, ho4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))⟩
    (fun V hV' L' hL' hi => ⟨(hmom' V hV' L' hL' hi).1, (hmom' V hV' L' hL' hi).2.1⟩) n3.2 n4.2 hBD
    (hsum (F.βs m) S.s _ _ _ (by linarith) rfl n5 n6 (by positivity) n3.1 (by positivity) n4.1)
  have hQ0 : 0 < Q := by linarith
  have h1 := abs_formal_le S (gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (torusYj K (W F m hm1.prev) H)
    (remainderR F m hm1.prev (W F m hm1.prev)) (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K (F.side m)) L')) V hj
  have h2 := hT3 V (L', k) (mem_product.2 ⟨(hmemI L').2 hL', mem_range.2 (Nat.lt_succ_of_le hk)⟩) j hj
  have h3 := hcov' (hcov V hV' L' hL' k hk).2
  have hi : AvgIntegrable S (localEval (polL K (F.side m) S.s n L')) V := by
    have h2 := ((hpol L' hL').1 V hV').const_mul Q
    refine h2.congr (.of_forall fun x => ?_)
    simp only [localEval_smul, smul_eq_mul]
    rw [mul_left_comm, ← mul_assoc Q, mul_inv_cancel₀ hQ0.ne', one_mul]
  have h4 := (hmom' V hV' L' hL' hi).2.2 k hk
  rw [avg_smul, abs_mul, abs_of_pos (inv_pos.2 hQ0)] at h1
  refine (mul_le_mul_of_nonneg_left h1 hQ0.le).trans ?_
  rw [mul_add, mul_add, ← mul_assoc Q, mul_inv_cancel₀ hQ0.ne', one_mul]
  have h5 : Q * (|Cc| * F.βs m ^ (-u + η)) ≤ 1 := by
    refine le_trans (le_mul_of_one_le_left (by positivity) ?_) n4.2
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  have h6 := (mul_le_mul_of_nonneg_left h3 hQ0.le).trans h5
  have h7 : M * radS D (F.βs m) ^ (3 * (n + 2)) ≤ ((n : ℝ) + 1) * (M * radS D (F.βs m) ^ (3 * (n + 2))) :=
    le_mul_of_one_le_left (by positivity) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  refine (add_le_add (add_le_add h4 h6) h2).trans ?_
  unfold bigP
  linarith

end YMFlow.M2.Proofs.OnEvent
