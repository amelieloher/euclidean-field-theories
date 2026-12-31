module

public import SigmaModel.Proofs.Euclid.Parameters.CoordinateJets
public import SigmaModel.Proofs.Euclid.Parameters.FamilyJets
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Stiff.RegularFamily.Bounds

/-!
# A Euclidean family in new parameters and scaled coordinates
General lemma used for `ScaledLaw` (P2:L2714–2716). If `F` is a family of strongly convex
potentials with parameters in `U`, `φ` is smooth with values in `U`, `0 < a` and `s ≠ 0`, then
`a * (F (φ t) (s • y) - c)` is again such a family, with convexity constant `a * s^2 * γ`.
-/

public section

open Set Filter SigmaModel.LiftFlatScore

namespace SigmaModel.ScaledLaw

variable {κ κ' ι : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The mixed coordinate derivatives of order at most `n` control the joint jets. -/
theorem joint_jets {U : Set (κ → ℝ)} {F : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hF : EuclidParamTest U F) {S : Set (κ → ℝ)} (hS : S ⊆ U)
    (hb : ∀ J, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ t ∈ S, ∀ z,
      |euclidMixed F J t z| ≤ C * (1 + ‖z‖) ^ k) (n : ℕ) :
    ∃ (B : ℝ) (K : ℕ), 0 ≤ B ∧ ∀ t ∈ S, ∀ z,
      JetAt n (Function.uncurry F) (t, z) (B * (1 + ‖z‖) ^ K) := by
  let E : ((κ ⊕ EuclidCoord ι d) → ℝ) ≃L[ℝ] (κ → ℝ) × EuclidCoords ι d :=
    ContinuousLinearEquiv.sumPiEquivProdPi ℝ κ (EuclidCoord ι d) (fun _ => ℝ)
  have hE (a : κ ⊕ EuclidCoord ι d) :
      E (Pi.single a 1) = EuclidRecursion.jetDirection a := by
    cases a with
    | inl k =>
      refine Prod.ext (funext fun j => ?_) (funext fun c => ?_)
      · change (Pi.single (Sum.inl k : κ ⊕ EuclidCoord ι d) (1:ℝ) : _ → ℝ) (Sum.inl j) =
          (Pi.single k (1:ℝ) : κ → ℝ) j
        simp [Pi.single_apply]
      · change (Pi.single (Sum.inl k : κ ⊕ EuclidCoord ι d) (1:ℝ) : _ → ℝ) (Sum.inr c) = 0
        simp
    | inr e =>
      refine Prod.ext (funext fun j => ?_) (funext fun c => ?_)
      · change (Pi.single (Sum.inr e : κ ⊕ EuclidCoord ι d) (1:ℝ) : _ → ℝ) (Sum.inl j) = 0
        simp
      · change (Pi.single (Sum.inr e : κ ⊕ EuclidCoord ι d) (1:ℝ) : _ → ℝ) (Sum.inr c) =
          (Pi.single e (1:ℝ) : EuclidCoords ι d) c
        simp [Pi.single_apply]
  have hW : IsOpen (U ×ˢ (univ : Set (EuclidCoords ι d))) := hF.1.prod isOpen_univ
  have hone (j : ℕ) : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ t ∈ S, ∀ z,
      ‖iteratedFDeriv ℝ j (Function.uncurry F) (t, z)‖ ≤ C * (1 + ‖z‖) ^ k := by
    have h := fun a : Fin j → κ ⊕ EuclidCoord ι d => hb (List.ofFn a)
    choose A k hA hAk using h
    let C₀ := ∑ a, A a
    let K := ∑ a, k a
    have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun a _ => hA a
    let N : ℝ := Fintype.card (Fin j → κ ⊕ EuclidCoord ι d)
    let Ei : ((κ → ℝ) × EuclidCoords ι d) →L[ℝ] ((κ ⊕ EuclidCoord ι d) → ℝ) :=
      E.symm.toContinuousLinearMap
    let M : ℝ := ‖Ei‖
    refine ⟨N * C₀ * M ^ j, K, by positivity, fun t ht z => ?_⟩
    have hp : (t, z) ∈ U ×ˢ (univ : Set (EuclidCoords ι d)) := ⟨hS ht, trivial⟩
    have hsm : ContDiffAt ℝ (j : ℕ) (Function.uncurry F) (t, z) :=
      (hF.2.1.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast le_top)
    set T := iteratedFDeriv ℝ j (Function.uncurry F) (t, z) with hT
    set T' := T.compContinuousLinearMap
      (fun _ => (E : ((κ ⊕ EuclidCoord ι d) → ℝ) →L[ℝ] (κ → ℝ) × EuclidCoords ι d)) with hT'
    have hcoord : ‖T'‖ ≤ N * (C₀ * (1 + ‖z‖) ^ K) := by
      refine EuclidParameters.norm_le_coordinate_bound T' (by positivity) fun a => ?_
      have he : T' (fun i => Pi.single (a i) 1) =
          euclidMixed F (List.ofFn a) t z := by
        have h1 : T' (fun i => Pi.single (a i) 1) =
            T (fun i => EuclidRecursion.jetDirection (a i)) := by
          rw [hT', ContinuousMultilinearMap.compContinuousLinearMap_apply]
          exact congrArg T (funext fun i => hE (a i))
        have h2 := EuclidRecursion.mixed_word hF.1 hF.2.1 (List.ofFn a) hp
        have h3 := EuclidRecursion.directionWord_ofFn_at j
          (fun i => EuclidRecursion.jetDirection (a i)) (Function.uncurry F) (t, z) hsm
        have h4 : List.ofFn (fun i => EuclidRecursion.jetDirection (d := d) (a i)) =
            (List.ofFn a).map (EuclidRecursion.jetDirection (d := d)) := by
          rw [List.map_ofFn]
          rfl
        rw [h4] at h3
        rw [h1]
        exact (h2.trans h3).symm
      rw [he, Real.norm_eq_abs]
      refine (hAk a t ht z).trans (mul_le_mul ?_ ?_ (by positivity) hC₀)
      · exact Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ a)
      · exact pow_le_pow_right₀ (by linarith [norm_nonneg z])
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    have hback : T = T'.compContinuousLinearMap (fun _ => Ei) := by
      ext v
      refine congrArg T (funext fun i => ?_)
      exact (E.apply_symm_apply (v i)).symm
    rw [hback]
    refine (T'.norm_compContinuousLinearMap_le _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_right hcoord (by positivity)).trans_eq ?_
    ring
  choose C k hC hCk using fun j : Fin (n+1) => hone j
  refine ⟨∑ j, C j, ∑ j, k j, Finset.sum_nonneg fun j _ => hC j, fun t ht z => ⟨?_, ?_⟩⟩
  · have hp : (t, z) ∈ U ×ˢ (univ : Set (EuclidCoords ι d)) := ⟨hS ht, trivial⟩
    exact (hF.2.1.contDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast le_top)
  · intro j hj
    let i : Fin (n+1) := ⟨j, Nat.lt_succ_of_le hj⟩
    refine (hCk i t ht z).trans (mul_le_mul ?_ ?_ (by positivity)
      (Finset.sum_nonneg fun j _ => hC j))
    · exact Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
    · exact pow_le_pow_right₀ (by linarith [norm_nonneg z])
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

omit [DecidableEq ι] in
private theorem coordDeriv_affine (a c s : ℝ) {f : EuclidCoords ι d → ℝ}
    (hf : ContDiff ℝ 1 f) (e : EuclidCoord ι d) [DecidableEq (EuclidCoord ι d)]
    (y : EuclidCoords ι d) :
    Bg.coordDeriv e (fun y => a * (f (s • y) - c)) y = a * s * Bg.coordDeriv e f (s • y) := by
  have h1 : HasFDerivAt f (fderiv ℝ f (s • y)) (s • y) :=
    (hf.differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclidCoords ι d => s • y)
      (s • ContinuousLinearMap.id ℝ (EuclidCoords ι d)) y :=
    (hasFDerivAt_id y).const_smul s
  have h3 := ((h1.comp y h2).sub_const c).const_mul a
  unfold Bg.coordDeriv
  rw [show (fun y => a * (f (s • y) - c)) =
    fun y => a * ((f ∘ fun y => s • y) y - c) from rfl, h3.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

private theorem euclidHess_affine (a c s : ℝ) {f : EuclidCoords ι d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (y : EuclidCoords ι d) (e e' : EuclidCoord ι d) :
    euclidHess (fun y => a * (f (s • y) - c)) y e e' =
      a * s^2 * euclidHess f (s • y) e e' := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 : ContDiff ℝ 1 (Bg.coordDeriv e f) :=
    (hf2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  unfold euclidHess
  have h3 : Bg.coordDeriv e (fun y => a * (f (s • y) - c)) =
      fun y => (a * s) * (Bg.coordDeriv e f (s • y) - 0) := by
    funext y
    rw [coordDeriv_affine a c s h1, sub_zero]
  rw [h3, coordDeriv_affine (a * s) 0 s h2]
  ring

omit [DecidableEq ι] in
private theorem jets_affine (a c s : ℝ) {f : EuclidCoords ι d → ℝ}
    (hf : Bg.HasPolynomialJets f) :
    Bg.HasPolynomialJets (fun y => a * (f (s • y) - c)) := by
  let L : EuclidCoords ι d →L[ℝ] EuclidCoords ι d := s • ContinuousLinearMap.id ℝ _
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := hf.1
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun y => f (s • y)) := hfs.comp L.contDiff
  refine ⟨contDiff_const.mul (hcomp.sub contDiff_const), fun r => ?_⟩
  have h := fun j : Fin (r+1) => hf.2 j
  choose C k hC hCk using h
  let B := ∑ j, C j
  let K := ∑ j, k j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hC j
  refine ⟨‖a‖ * (B * (1 + |s|) ^ K * (max 1 ‖L‖) ^ r + ‖c‖), K, by positivity, fun y => ?_⟩
  have hjet : JetAt r f (0 + L y) (B * ((1 + |s|) ^ K * (1 + ‖y‖) ^ K)) := by
    refine ⟨hfs.contDiffAt.of_le (by exact_mod_cast le_top), fun j hj => ?_⟩
    let i : Fin (r+1) := ⟨j, Nat.lt_succ_of_le hj⟩
    rw [zero_add]
    have hL : L y = s • y := rfl
    refine (hCk i (L y)).trans (mul_le_mul
      (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) ?_ (by positivity) hB)
    rw [← mul_pow]
    have h1 : 1 + ‖L y‖ ≤ (1 + |s|) * (1 + ‖y‖) := by
      rw [hL, norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg s, norm_nonneg y]
    exact (pow_le_pow_left₀ (by positivity) h1 _).trans
      (pow_le_pow_right₀ (by nlinarith [abs_nonneg s, norm_nonneg y])
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  have h1 := JetAt.affine (g := f) L 0 hjet
  have h2 := (h1.sub (JetAt.const r c y)).smul a
  have h3 := h2.norm_le r le_rfl
  simp only [zero_add] at h3
  refine h3.trans ?_
  have hy : (1:ℝ) ≤ (1 + ‖y‖) ^ K := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))
  have hc := le_mul_of_one_le_right (norm_nonneg c) hy
  have := mul_le_mul_of_nonneg_left (add_le_add_right hc
    (B * (1 + |s|) ^ K * (max 1 ‖L‖) ^ r * (1 + ‖y‖) ^ K)) (norm_nonneg a)
  nlinarith

/-- A smooth change of parameters, a scaling of the coordinates, a positive factor and an
additive constant keep a Euclidean family. -/
theorem family_reparam {U : Set (κ → ℝ)} {F : (κ → ℝ) → EuclidCoords ι d → ℝ} {γ : ℝ}
    (hF : EuclidFamily U F γ) {V : Set (κ' → ℝ)} (hV : IsOpen V) {φ : (κ' → ℝ) → (κ → ℝ)}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ V) (hm : MapsTo φ V U) {a s : ℝ} (ha : 0 < a) (hs : s ≠ 0)
    (c : ℝ) :
    EuclidFamily V (fun t y => a * (F (φ t) (s • y) - c)) (a * s^2 * γ) := by
  set G : (κ' → ℝ) → EuclidCoords ι d → ℝ := fun t y => a * (F (φ t) (s • y) - c) with hG
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G) (V ×ˢ univ) := by
    have hΦ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (κ' → ℝ) × EuclidCoords ι d => (φ p.1, s • p.2)) (V ×ˢ univ) :=
      (hφ.comp contDiff_fst.contDiffOn fun p hp => hp.1).prodMk
        (contDiff_snd.const_smul s).contDiffOn
    exact contDiffOn_const.mul ((hF.1.2.1.comp hΦ fun p hp => ⟨hm hp.1, trivial⟩).sub
      contDiffOn_const)
  -- a compact ball of parameters which is carried into a ball of the old family
  have hball : ∀ t ∈ V, ∀ r : ℝ, 0 < r → ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall t ρ ⊆ V ∧
      MapsTo φ (Metric.closedBall t ρ) (Metric.ball (φ t) r) := by
    intro t ht r hr
    have h : V ∩ φ ⁻¹' Metric.ball (φ t) r ∈ nhds t :=
      inter_mem (hV.mem_nhds ht) ((hφ.continuousOn.continuousAt (hV.mem_nhds ht)).preimage_mem_nhds
        (Metric.ball_mem_nhds _ hr))
    obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
    exact ⟨ρ, hρ, fun u hu => (hsub hu).1, fun u hu => (hsub hu).2⟩
  have htest : EuclidParamTest V G := by
    refine ⟨hV, hGs, fun t ht => ?_⟩
    obtain ⟨r, hr, hsub, hb⟩ := hF.1.2.2 (φ t) (hm ht)
    obtain ⟨ρ, hρ, hρV, hρm⟩ := hball t ht r hr
    refine ⟨ρ, hρ, Metric.ball_subset_closedBall.trans hρV, fun J => ?_⟩
    set n := J.length with hn
    obtain ⟨B, K, hB, hjet⟩ := joint_jets hF.1 hsub hb n
    obtain ⟨A, hA, hφj⟩ := JetAt.compact (r := n) (f := φ) (isCompact_closedBall t ρ)
      (fun u hu => (hφ.contDiffAt (hV.mem_nhds (hρV hu))).of_le (by exact_mod_cast le_top))
    let L₁ := ContinuousLinearMap.fst ℝ (κ' → ℝ) (EuclidCoords ι d)
    let L₂ := s • ContinuousLinearMap.snd ℝ (κ' → ℝ) (EuclidCoords ι d)
    let R := ‖t‖ + ρ + 1
    have hR : 1 ≤ R := le_add_of_nonneg_left (add_nonneg (norm_nonneg t) hρ.le)
    let P := (n.factorial : ℝ) * A * (max 1 ‖L₁‖ * R) ^ n + ‖L₂‖ * R
    have hP : 0 ≤ P := by positivity
    let Q := B * (1 + |s|) ^ K
    refine ⟨‖a‖ * ((n.factorial : ℝ) * Q * (max 1 (2 * P)) ^ n + ‖c‖), K + n * n,
      by positivity, fun u hu y => ?_⟩
    have huc := Metric.ball_subset_closedBall hu
    have huV := hρV huc
    refine (RegularFamily.mixed_le_iterated hV hGs J huV y).trans ?_
    set p : (κ' → ℝ) × EuclidCoords ι d := (u, y) with hp
    set w := 1 + ‖y‖ with hw
    have hw1 : 1 ≤ w := le_add_of_nonneg_right (norm_nonneg y)
    have hpn : max 1 ‖p‖ ≤ R * w := by
      have hu' : ‖u‖ ≤ ‖t‖ + ρ := by
        have h := norm_le_norm_add_norm_sub' u t
        rw [Metric.mem_closedBall, dist_eq_norm] at huc
        linarith
      refine max_le (one_le_mul_of_one_le_of_one_le hR hw1) ?_
      rw [hp, Prod.norm_def]
      refine max_le ?_ ?_
      · exact hu'.trans ((show ‖t‖ + ρ ≤ R by simp [R]).trans
          (le_mul_of_one_le_right (zero_le_one.trans hR) hw1))
      · change ‖y‖ ≤ R * w
        exact (show ‖y‖ ≤ w by simp [w]).trans (le_mul_of_one_le_left (zero_le_one.trans hw1) hR)
    have h1 : JetAt n (φ ∘ L₁) p ((n.factorial : ℝ) * A * (max 1 (‖L₁‖ * max 1 ‖p‖)) ^ n) :=
      (JetAt.linear (r := n) L₁ p).comp (hφj u huc)
    have h2 : JetAt n L₂ p (‖L₂‖ * max 1 ‖p‖) := JetAt.linear L₂ p
    have hΦ : JetAt n (fun q => (φ q.1, s • q.2)) p (P * w ^ n + P * w) := by
      refine (h1.pair h2).mono (max_le ?_ ?_)
      · have h3 : max 1 (‖L₁‖ * max 1 ‖p‖) ≤ max 1 ‖L₁‖ * R * w := by
          rw [mul_assoc]
          refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
            (one_le_mul_of_one_le_of_one_le hR hw1)) ?_
          exact mul_le_mul (le_max_right _ _) hpn (by positivity) (by positivity)
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 n)
          (by positivity)).trans ?_
        rw [mul_pow, ← mul_assoc]
        refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        exact le_add_of_nonneg_right (by positivity)
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        refine (mul_le_mul_of_nonneg_left hpn (norm_nonneg _)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hH : JetAt n (Function.uncurry F) (φ u, s • y) (Q * w ^ K) := by
      refine (hjet (φ u) (hρm huc) (s • y)).mono ?_
      have h3 : 1 + ‖s • y‖ ≤ (1 + |s|) * w := by
        rw [norm_smul, Real.norm_eq_abs, hw]
        nlinarith [abs_nonneg s, norm_nonneg y]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 K) hB).trans_eq ?_
      rw [mul_pow, ← mul_assoc]
    have hcomp := hΦ.comp (g := Function.uncurry F) hH
    have hfin := (hcomp.sub (JetAt.const n c p)).smul a
    have h4 := hfin.norm_le n le_rfl
    refine le_trans h4 ?_
    have hM : max 1 (P * w ^ n + P * w) ≤ max 1 (2 * P) * w ^ n ∨ n = 0 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact Or.inr h0
      · refine Or.inl (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (one_le_pow₀ hw1)) ?_)
        have h5 : w ≤ w ^ n := le_self_pow₀ hw1 h0.ne'
        have h6 := mul_le_mul_of_nonneg_left h5 hP
        have h7 := mul_le_mul_of_nonneg_right (le_max_right 1 (2*P))
          (pow_nonneg (zero_le_one.trans hw1) n)
        nlinarith
    have hM' : (max 1 (P * w ^ n + P * w)) ^ n ≤ (max 1 (2 * P)) ^ n * w ^ (n * n) := by
      rcases hM with h | h
      · rw [pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h n
      · simp [h]
    have h8 : (1:ℝ) ≤ w ^ (K + n * n) := one_le_pow₀ hw1
    rw [mul_assoc ‖a‖ _ (w ^ (K + n * n))]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
    rw [add_mul ((n.factorial : ℝ) * Q * (max 1 (2 * P)) ^ n) ‖c‖]
    refine add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg c) h8)
    refine (mul_le_mul_of_nonneg_left hM' (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  refine ⟨htest, fun t ht => ?_, fun t ht => ?_⟩
  · have hP := hF.2.1 (φ t) (hm ht)
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (F (φ t)) := hP.2.1.1
    have hfac : 0 < a * s^2 := mul_pos ha (sq_pos_of_ne_zero hs)
    obtain ⟨M, hM⟩ := hP.2.2.2
    refine ⟨mul_pos hfac hP.1, jets_affine a c s hP.2.1, fun y v => ?_,
      a * s^2 * M, fun y e e' => ?_⟩
    · have h := mul_le_mul_of_nonneg_left (hP.2.2.1 (s • y) v) hfac.le
      rw [← mul_assoc] at h
      refine h.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [show G t = fun y => a * (F (φ t) (s • y) - c) from rfl, euclidHess_affine a c s hsm]
      ring
    · rw [show G t = fun y => a * (F (φ t) (s • y) - c) from rfl, euclidHess_affine a c s hsm,
        abs_mul, abs_of_pos hfac]
      exact mul_le_mul_of_nonneg_left (hM _ _ _) hfac.le
  · obtain ⟨r, M, hr, _, hM⟩ := hF.2.2 (φ t) (hm ht)
    obtain ⟨ρ, hρ, hρV, hρm⟩ := hball t ht r hr
    have hfac : 0 < a * s^2 := mul_pos ha (sq_pos_of_ne_zero hs)
    refine ⟨ρ, a * s^2 * M, hρ, Metric.ball_subset_closedBall.trans hρV, fun u hu y e e' => ?_⟩
    have huc := Metric.ball_subset_closedBall hu
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (F (φ u)) := (hF.2.1 (φ u) (hm (hρV huc))).2.1.1
    rw [show G u = fun y => a * (F (φ u) (s • y) - c) from rfl, euclidHess_affine a c s hsm,
      abs_mul, abs_of_pos hfac]
    exact mul_le_mul_of_nonneg_left (hM _ (hρm huc) _ _ _) hfac.le

end SigmaModel.ScaledLaw
