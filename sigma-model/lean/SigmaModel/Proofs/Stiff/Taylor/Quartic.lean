module

public import SigmaModel.Proofs.Stiff.Taylor.Terms
public import SigmaModel.Proofs.Compact.Quartic.Taylor
public import SigmaModel.Proofs.Compact.Minimum.Composition
public import SigmaModel.Proofs.Pred.Incoming.Regular
public import SigmaModel.Proofs.Pred.Distance.GridDistance

/-!
# The quartic term of the incoming energy for ConditionalTaylor, P2:L1021–1027, L2980–3064

The incoming remainder has the quartic Taylor bound of `CompactQuartic.quartic_global`
(which contains the folding of the path to an aligned field).  Composed with the folded
spins, after rescaling by the chart radius, it gives jets of order four with decay in the
coarse distance of any two of the labels.
-/

public section

namespace SigmaModel.ConditionalTaylor

open Compact CompactQuartic SigmaModel.Pred PredIncoming Set
open scoped Topology

/-- Derivatives of a rescaled function; no smoothness is needed. -/
theorem iteratedFDeriv_comp_scale {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {τ : ℝ} (hτ : τ ≠ 0) (f : V → W) (n : ℕ) (x : V)
    (v : Fin n → V) :
    iteratedFDeriv ℝ n (fun z => f (τ • z)) x v =
      τ ^ n • iteratedFDeriv ℝ n f (τ • x) v := by
  let e : V ≃L[ℝ] V :=
    { LinearEquiv.smulOfNeZero ℝ V τ hτ with
      continuous_toFun := continuous_const_smul τ
      continuous_invFun := continuous_const_smul (Units.mk0 τ hτ)⁻¹ }
  have h := e.iteratedFDerivWithin_comp_right f (s := univ) uniqueDiffOn_univ (x := x)
    (mem_univ _) n
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  have h' : iteratedFDeriv ℝ n (fun z => f (τ • z)) x =
      (iteratedFDeriv ℝ n f (τ • x)).compContinuousLinearMap fun _ => (e : V →L[ℝ] V) := h
  rw [h', ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ n f (τ • x) (fun i => τ • v i) = _
  rw [ContinuousMultilinearMap.map_smul_univ (iteratedFDeriv ℝ n f (τ • x)) (fun _ => τ) v,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sup metric of a coarse torus. -/
@[instance_reducible] noncomputable def coarseMetric (R : ℕ) [NeZero R] :
    PseudoMetricSpace (Site R R) where
  dist x y := siteDist x y
  dist_self x := by rw [(Bg.PathGeometry.dist_zero_iff x x).mpr rfl, Nat.cast_zero]
  dist_comm x y := by rw [Bg.PathGeometry.dist_comm]
  dist_triangle x y z := by exact_mod_cast Bg.PathGeometry.dist_triangle x y z

theorem siteDist_le_diameter {R m : ℕ} [NeZero R] (I : Fin m → Site R R) (i j : Fin m) :
    siteDist (I i) (I j) ≤ Compact.diameter I := by
  unfold Compact.diameter
  refine le_trans ?_ (le_ciSup (f := fun j => ⨆ k, siteDist (I j) (I k))
    (Set.finite_range _).bddAbove i)
  exact le_ciSup (f := fun k => siteDist (I i) (I k)) (Set.finite_range _).bddAbove j

/-- The jets of order one to four of the incoming remainder on its chart. -/
theorem remainder_jets (d : ℕ) (hd : 2 ≤ d) {csp B M M' : ℝ} (hcsp : 0 < csp) (hB : 0 < B)
    (hM : 0 < M) (hM' : 0 < M') :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ (τ b p : ℝ)
      (U : Config (Site R R) (d+1) → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      0 < b → 0 < τ → τ ≤ 1 → Pred.StepRegular τ csp b (fun _ => M) M' p U K →
      (∀ x y, |K x y| ≤ B * Real.exp (-2 * csp * siteDist x y)) →
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (remainder K U)) (ambientChart (chart τ)) ∧
      ∀ q ∈ chart τ, ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∀ (I : Fin n → Site R R)
        (v : Fin n → Amb (d+1)), (∀ j, ‖v j‖ ≤ 1) →
        |jet (remainder K U) q I v| ≤
          D * τ ^ (4 - n) * Real.exp (-(csp / 8) * Compact.diameter I) := by
  obtain ⟨Cu, au, _, _, hreg⟩ :=
    CutIncomingRegular.proof (d+1) (by omega) csp B hcsp hB M M' hM hM'
  have hMM : 0 < max M M' := lt_max_of_lt_left hM
  obtain ⟨D, hD, hq⟩ := quartic_global (d+1) (by omega) (B := max M M') (r := csp) hMM hcsp
  refine ⟨D + max M M', by positivity, ?_⟩
  intro R _ hR τ b p U K hb hτ hτ1 hstep hK
  have hU : IsRegularEnergy τ Cu au U := hreg R hR b τ p (fun _ => M) hb hτ rfl U K hstep hK
  have hF : IsRegularEnergy τ (max M M') csp (remainder K U) := by
    refine ⟨remainder_smooth hU K, remainder_invariant hU K, ?_, ?_⟩
    · intro q hq m hm hm' I v hv
      exact ((hstep.2.2.2 m hm (hm'.trans (by decide)) I v hv q hq).1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    · intro q hq q' hq' m hm hm' I v hv i l he
      have hh := (hstep.2.2.2 m hm (hm'.trans (by decide)) I v hv q hq).2 q' hq' i l he
      rw [ite_eq_left (hm'.trans_lt (by decide))] at hh
      rw [mul_comm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  refine ⟨hF.1, fun q hqc n hn hn4 I v hv => ?_⟩
  have hτn : 0 ≤ τ ^ (4 - n) := pow_nonneg hτ.le _
  rcases Nat.lt_or_ge n 4 with h3 | h4
  · have h := hq R τ (remainder K U) hF (remainder_aligned_flat hU hstep.2.2.1 hτ) q hqc τ hτ.le
      hτ1 (fun e => (hqc e).le) n hn (by omega) I v hv
    refine h.trans ?_
    gcongr
    linarith
  · obtain rfl : n = 4 := by omega
    have h := hF.2.2.1 q hqc 4 (by omega) le_rfl I v hv
    refine h.trans ?_
    rw [Nat.sub_self, pow_zero, mul_one]
    refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
    have h0 : (0 : ℝ) ≤ Compact.diameter I := Nat.cast_nonneg _
    nlinarith

/-- The same bound for block-supported directions of any length, with decay in the coarse
distance of two of the blocks. -/
theorem outer_bound {d : ℕ} {csp D τ : ℝ} (g : Grid) (hg : g.Legal) (hL : 8 ≤ g.L * csp)
    (hcsp : 0 < csp) (hD : 0 ≤ D) (hτ : 0 ≤ τ) (W : Config g.X (d+1) → ℝ)
    (q : Config g.X (d+1)) {n : ℕ}
    (h : ∀ (I : Fin n → g.X) (v : Fin n → Amb (d+1)), (∀ j, ‖v j‖ ≤ 1) →
      |jet W q I v| ≤ D * τ ^ (4 - n) * Real.exp (-(csp / 8) * Compact.diameter I))
    (i j : Fin n) (s : Fin n → g.X) (w : Fin n → Amb (d+1)) :
    ‖iteratedFDeriv ℝ n (normalizedExtension W) (fun x => (q x : Amb (d+1)))
        (fun k => Pi.single (s k) (w k))‖ ≤
      D * Real.exp 2 * τ ^ (4 - n) *
        Real.exp (-(siteDist (g.index (s i)) (g.index (s j)) : ℝ)) * ∏ k, ‖w k‖ := by
  set M := iteratedFDeriv ℝ n (normalizedExtension W) (fun x => (q x : Amb (d+1))) with hM
  let u (k : Fin n) : Amb (d+1) := ‖w k‖⁻¹ • w k
  have hu (k : Fin n) : ‖u k‖ ≤ 1 := by
    change ‖‖w k‖⁻¹ • w k‖ ≤ 1
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hwu : (fun k => (Pi.single (s k) (w k) : g.X → Amb (d+1))) =
      fun k => ‖w k‖ • Pi.single (s k) (u k) := by
    funext k
    rw [← Pi.single_smul']
    congr 1
    change w k = ‖w k‖ • (‖w k‖⁻¹ • w k)
    rcases eq_or_ne (w k) 0 with h0 | h0
    · simp [h0]
    · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h0)]
  have hdist : (g.L : ℝ) * ((siteDist (g.index (s i)) (g.index (s j)) : ℝ) - 2) ≤
      (siteDist (s i) (s j) : ℝ) := (CutGridDistance.proof.1 g hg).1 (s i) (s j)
  have hexp : Real.exp (-(csp / 8) * Compact.diameter s) ≤
      Real.exp 2 * Real.exp (-(siteDist (g.index (s i)) (g.index (s j)) : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hdd : (siteDist (s i) (s j) : ℝ) ≤ Compact.diameter s := by
      exact_mod_cast siteDist_le_diameter s i j
    set dc : ℝ := (siteDist (g.index (s i)) (g.index (s j)) : ℝ)
    have h0 : (0 : ℝ) ≤ Compact.diameter s := Nat.cast_nonneg _
    rcases le_or_gt dc 2 with h2 | h2
    · nlinarith
    · have h1 : (g.L : ℝ) * (dc - 2) ≤ Compact.diameter s := hdist.trans hdd
      have h3 : 8 * (dc - 2) ≤ (g.L * csp) * (dc - 2) :=
        mul_le_mul_of_nonneg_right hL (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h1 hcsp.le
      nlinarith
  have hb : ‖M (fun k => Pi.single (s k) (u k))‖ ≤
      D * Real.exp 2 * τ ^ (4 - n) *
        Real.exp (-(siteDist (g.index (s i)) (g.index (s j)) : ℝ)) := by
    refine (h s u hu).trans ?_
    refine (mul_le_mul_of_nonneg_left hexp (mul_nonneg hD (pow_nonneg hτ _))).trans_eq ?_
    ring
  have he : M (fun k => Pi.single (s k) (w k)) =
      (∏ k, ‖w k‖) • M (fun k => Pi.single (s k) (u k)) := by
    rw [hwu]
    exact ContinuousMultilinearMap.map_smul_univ M (fun k => ‖w k‖) _
  have hp : (0 : ℝ) ≤ ∏ k, ‖w k‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [he, norm_smul, Real.norm_of_nonneg hp, mul_comm]
  exact mul_le_mul_of_nonneg_right hb hp

/-- A sum over fine sites of a function of the block. -/
theorem sum_block_le (g : Grid) (hg : g.Legal) (f : g.Y → ℝ) (hf : ∀ Y, 0 ≤ f Y) :
    ∑ x, f (g.index x) ≤ (g.L + 1 : ℝ) ^ 2 * ∑ Y, f Y := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ g.index f, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf Y)
  exact_mod_cast CompactMargins.block_card g hg Y

namespace Pt

variable {K : Consts} {d : ℕ}

/-- The incoming remainder at the folded spins. -/
@[expose] noncomputable def incomingTerm (P : Pt K d) (w : P.Par) : ℝ :=
  normalizedExtension (remainder P.D.incoming.K P.D.incoming.U) (fun x => P.qx x w)

/-- The jets of the incoming remainder at the folded spins, P2:L2980–3064. -/
theorem incoming_bound (hd : 2 ≤ d) (F : Funs d K.χ) (hr : 0 < K.r) {csp B M M' : ℝ}
    (hcsp : 0 < csp) (hB : 0 < B) (hM : 0 < M) (hM' : 0 < M') (L : ℕ) (hL : 8 ≤ L * csp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d, P.g.L = L → ∀ p : ℝ, 0 < P.D.b →
      Pred.StepRegular P.τ csp P.D.b (fun _ => M) M' p P.D.incoming.U P.D.incoming.K →
      (∀ x y, |P.D.incoming.K x y| ≤ B * Real.exp (-2 * csp * siteDist x y)) →
      ContDiffOn ℝ (⊤ : ℕ∞) P.incomingTerm P.Q.U ∧
      ∀ a, 1 ≤ a → a ≤ 4 → ∀ J : Fin a → Fin P.m, ∀ u v : Fin a,
        ‖P.Q.jet P.incomingTerm J‖ ≤
          C * P.τ ^ (4 - a) * Real.exp (-(K.r / 16) * P.dist (P.lab (J u)) (P.lab (J v))) := by
  obtain ⟨D, hD, hrem⟩ := remainder_jets d hd hcsp hB hM hM'
  obtain ⟨Cq, hCq, hqx⟩ := qx_sub_bd F
  obtain ⟨Mm, hMm, hmass⟩ := CompactQuartic.exp_mass (show 0 < K.r / 16 by positivity)
  set N : ℝ := max 1 ((L + 1 : ℝ) ^ 2 * Mm) with hN
  set B' : ℝ := max 1 Cq with hB'
  set Co : ℝ := D * Real.exp 2 with hCo
  have hN1 : 1 ≤ N := le_max_left _ _
  have hB1 : 1 ≤ B' := le_max_left _ _
  have hCo0 : 0 ≤ Co := mul_nonneg hD (Real.exp_nonneg _)
  let T (a : ℕ) : ℝ := Fintype.card (OrderedFinpartition a) * Co * B' ^ a * N ^ a
  have hT (a : ℕ) : 0 ≤ T a := by
    have : 0 ≤ N := zero_le_one.trans hN1
    have : 0 ≤ B' := zero_le_one.trans hB1
    positivity
  refine ⟨∑ a ∈ Finset.range 5, T a, Finset.sum_nonneg fun a _ => hT a, ?_⟩
  intro P hPL p hb hstep hK
  have hτ : 0 < P.τ := P.τ_pos
  have hτ0 : P.τ ≠ 0 := hτ.ne'
  have hτ1 : P.τ ≤ 1 := P.τ_le.trans (by norm_num)
  have hfine : 3 ≤ P.g.fine := by
    obtain ⟨h1, h2, h3, _⟩ := P.legal
    have : 2 * 3 ≤ P.g.L * P.g.coarse := Nat.mul_le_mul h2 h1
    omega
  obtain ⟨hsm, hjets⟩ := hrem P.g.fine hfine P.τ P.D.b p P.D.incoming.U P.D.incoming.K hb hτ
    hτ1 hstep hK
  set W := remainder P.D.incoming.K P.D.incoming.U with hW
  -- smoothness of the folded spins
  have hqs (x : P.g.X) : ContDiffOn ℝ (⊤ : ℕ∞) (P.qx x) P.Q.U := by
    refine ((hqx P x).smooth.add (contDiffOn_const (c := P.qx x P.p₀))).congr fun w _ => ?_
    exact (sub_add_cancel _ _).symm
  have hqp : ContDiffOn ℝ (⊤ : ℕ∞) (fun w x => P.qx x w) P.Q.U := contDiffOn_pi.mpr hqs
  have hmaps : MapsTo (fun w x => P.qx x w) P.Q.U (ambientChart (chart P.τ)) := by
    intro w hw
    have hne (x : P.g.X) : P.qx x w ≠ 0 :=
      norm_pos_iff.mp (by rw [P.norm_qx hw]; norm_num)
    refine ⟨hne, fun e => ?_⟩
    change ‖hat (P.qx e.1 w) - hat (P.qx (e.1 + step P.g.fine P.g.fine e.2) w)‖ < P.τ
    have hh (x : P.g.X) : hat (P.qx x w) = P.qx x w := by
      rw [hat, P.norm_qx hw, inv_one, one_smul]
    rw [hh, hh]
    exact P.qx_chord hw e.1 e.2
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) P.incomingTerm P.Q.U := hsm.comp hqp hmaps
  refine ⟨hsmooth, fun a ha ha4 J u v => ?_⟩
  have hp0 : P.p₀ ∈ P.Q.U := P.Q.mem
  -- the base configuration
  let q₀ : Config P.g.X (d+1) := fun x =>
    ⟨P.qx x P.p₀, mem_sphere_zero_iff_norm.mpr (P.norm_qx hp0 x)⟩
  have hq₀ : q₀ ∈ chart P.τ := fun e => P.qx_chord hp0 e.1 e.2
  let f' (w : P.g.X → Amb (d+1)) : ℝ := (P.τ ^ 4)⁻¹ • normalizedExtension W (P.τ • w)
  let g' (w : P.Par) (x : P.g.X) : Amb (d+1) := P.τ⁻¹ • P.qx x w
  have hg'0 : P.τ • g' P.p₀ = fun x => (q₀ x : Amb (d+1)) := by
    funext x
    exact smul_inv_smul₀ hτ0 _
  have hcomp : f' ∘ g' = fun w => (P.τ ^ 4)⁻¹ • P.incomingTerm w := by
    funext w
    change (P.τ ^ 4)⁻¹ • normalizedExtension W (P.τ • g' w) = _
    have : P.τ • g' w = fun x => P.qx x w := by
      funext x
      exact smul_inv_smul₀ hτ0 _
    rw [this]
    rfl
  have hfs : ContDiffAt ℝ a (normalizedExtension W) (fun x => (q₀ x : Amb (d+1))) :=
    (smooth_at_config hsm hq₀).of_le (by exact_mod_cast le_top (a := (a : ℕ∞)))
  have hf' : ContDiffAt ℝ a f' (g' P.p₀) := by
    rw [← hg'0] at hfs
    exact (hfs.comp (g' P.p₀) (contDiffAt_id.const_smul P.τ)).const_smul _
  have hg' : ContDiffAt ℝ a g' P.p₀ :=
    contDiffAt_pi.mpr fun x => (JetData.contDiffAt_of (Q := P.Q) (hqs x) a).const_smul _
  -- the outer jets
  have houter : ∀ k : ℕ, 0 < k → k ≤ a → ∀ i j : Fin k, ∀ s : Fin k → P.g.X,
      ∀ w : Fin k → Amb (d+1),
      ‖iteratedFDeriv ℝ k f' (g' P.p₀) (fun b => Pi.single (s b) (w b))‖ ≤
        Co * @Real.exp (-K.r * @dist _ (coarseMetric P.g.coarse).toDist
          (P.g.index (s i)) (P.g.index (s j))) * ∏ b, ‖w b‖ := by
    intro k hk hka i j s w
    have hk4 : k ≤ 4 := hka.trans ha4
    have hfk : ContDiffAt ℝ k (normalizedExtension W) (P.τ • g' P.p₀) := by
      rw [hg'0]
      exact (smooth_at_config hsm hq₀).of_le (by exact_mod_cast le_top (a := (k : ℕ∞)))
    have he : iteratedFDeriv ℝ k f' (g' P.p₀) (fun b => Pi.single (s b) (w b)) =
        (P.τ ^ 4)⁻¹ • (P.τ ^ k • iteratedFDeriv ℝ k (normalizedExtension W)
          (fun x => (q₀ x : Amb (d+1))) (fun b => Pi.single (s b) (w b))) := by
      have h1 : ContDiffAt ℝ k (fun w => normalizedExtension W (P.τ • w)) (g' P.p₀) :=
        hfk.comp (g' P.p₀) (contDiffAt_id.const_smul P.τ)
      change iteratedFDeriv ℝ k (fun w => (P.τ ^ 4)⁻¹ • normalizedExtension W (P.τ • w))
        (g' P.p₀) _ = _
      rw [iteratedFDeriv_const_smul_apply' h1, smul_apply,
        iteratedFDeriv_comp_scale hτ0, hg'0]
    have ho := outer_bound (d := d) (τ := P.τ) P.g P.legal (by rw [hPL]; exact hL) hcsp hD hτ.le
      W q₀ (fun I v hv => hjets q₀ hq₀ k hk hk4 I v hv) i j s w
    have hsc : (P.τ ^ 4)⁻¹ * P.τ ^ k * P.τ ^ (4 - k) = 1 := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hk4, inv_mul_cancel₀ (pow_ne_zero _ hτ0)]
    have hτk : 0 ≤ (P.τ ^ 4)⁻¹ * P.τ ^ k :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hτ.le _)) (pow_nonneg hτ.le _)
    rw [he, smul_smul, norm_smul, Real.norm_of_nonneg hτk]
    refine (mul_le_mul_of_nonneg_left ho hτk).trans ?_
    have hw : (0 : ℝ) ≤ ∏ b, ‖w b‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    set dc : ℝ := (siteDist (P.g.index (s i)) (P.g.index (s j)) : ℝ) with hdc
    have hexp : Real.exp (-dc) ≤ Real.exp (-K.r * dc) := by
      have h0 : 0 ≤ dc := Nat.cast_nonneg _
      have h1 : K.r ≤ 1 := K.r_le'.trans (by norm_num)
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc (P.τ ^ 4)⁻¹ * P.τ ^ k * (D * Real.exp 2 * P.τ ^ (4 - k) * Real.exp (-dc) * ∏ b, ‖w b‖)
        = ((P.τ ^ 4)⁻¹ * P.τ ^ k * P.τ ^ (4 - k)) * (Co * Real.exp (-dc) * ∏ b, ‖w b‖) := by
          rw [hCo]; ring
      _ = Co * Real.exp (-dc) * ∏ b, ‖w b‖ := by rw [hsc, one_mul]
      _ ≤ Co * Real.exp (-K.r * dc) * ∏ b, ‖w b‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hCo0) hw
  -- the inner jets
  have hinner : ∀ k : ℕ, 0 < k → k ≤ a → ∀ I : Fin k → Fin a, ∀ x j,
      ‖iteratedFDeriv ℝ k g' P.p₀ ((fun i => P.τ • P.dir (J i)) ∘ I) x‖ ≤
        B' * @Real.exp (-K.r * @dist _ (coarseMetric P.g.coarse).toDist
          (P.g.index x) (P.lab (J (I j)))) := by
    intro k hk hka I x j
    have hk4 : k ≤ 4 := hka.trans ha4
    have hqk : ContDiffAt ℝ k (P.qx x) P.p₀ := JetData.contDiffAt_of (Q := P.Q) (hqs x) k
    have hgk : ContDiffAt ℝ k g' P.p₀ :=
      contDiffAt_pi.mpr fun y => (JetData.contDiffAt_of (Q := P.Q) (hqs y) k).const_smul _
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P.g.X => Amb (d+1))
      x).iteratedFDeriv_comp_left hgk (le_refl (k : WithTop ℕ∞))
    have he : iteratedFDeriv ℝ k g' P.p₀ ((fun i => P.τ • P.dir (J i)) ∘ I) x =
        P.τ⁻¹ • (P.τ ^ k • P.Q.jet (P.qx x) (J ∘ I)) := by
      have h1 := congrArg (fun M => M ((fun i => P.τ • P.dir (J i)) ∘ I)) hproj
      change iteratedFDeriv ℝ k (fun w => P.τ⁻¹ • P.qx x w) P.p₀ _ =
        iteratedFDeriv ℝ k g' P.p₀ _ x at h1
      rw [← h1, iteratedFDeriv_const_smul_apply' hqk, smul_apply]
      congr 1
      change iteratedFDeriv ℝ k (P.qx x) P.p₀ (fun i => P.τ • P.dir (J (I i))) = _
      rw [ContinuousMultilinearMap.map_smul_univ (iteratedFDeriv ℝ k (P.qx x) P.p₀)
        (fun _ => P.τ) (fun i => P.dir (J (I i))), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rfl
    have hj : ‖P.Q.jet (P.qx x) (J ∘ I)‖ ≤
        Cq * P.τ ^ ((1 : ℤ) - k) * Real.exp (-K.r * max 0 (P.Q.reach (P.g.index x) (J ∘ I))) := by
      rw [← JetData.jet_sub_const (Q := P.Q) (hqs x) (P.qx x P.p₀) (by omega)]
      exact (hqx P x).bound k hk4 (J ∘ I)
    have hreach : P.dist (P.g.index x) (P.lab (J (I j))) ≤
        max 0 (P.Q.reach (P.g.index x) (J ∘ I)) :=
      le_trans (JetData.le_reach (Q := P.Q) (z := P.g.index x) (J ∘ I) j) (le_max_right _ _)
    have hτk : 0 ≤ P.τ⁻¹ * P.τ ^ k := mul_nonneg (inv_nonneg.mpr hτ.le) (pow_nonneg hτ.le _)
    have hsc : P.τ⁻¹ * P.τ ^ k * P.τ ^ ((1 : ℤ) - k) = 1 := by
      rw [← zpow_neg_one, ← zpow_natCast P.τ k, ← zpow_add₀ hτ0, ← zpow_add₀ hτ0,
        show (-1 : ℤ) + k + (1 - k) = 0 by ring, zpow_zero]
    rw [he, smul_smul, norm_smul, Real.norm_of_nonneg hτk]
    refine (mul_le_mul_of_nonneg_left hj hτk).trans ?_
    calc _ = (P.τ⁻¹ * P.τ ^ k * P.τ ^ ((1 : ℤ) - k)) *
          (Cq * Real.exp (-K.r * max 0 (P.Q.reach (P.g.index x) (J ∘ I)))) := by ring
      _ = Cq * Real.exp (-K.r * max 0 (P.Q.reach (P.g.index x) (J ∘ I))) := by rw [hsc, one_mul]
      _ ≤ B' * Real.exp (-K.r * P.dist (P.g.index x) (P.lab (J (I j)))) :=
          mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left hreach (neg_nonpos.mpr hr.le))) (Real.exp_nonneg _)
            (zero_le_one.trans hB1)
  -- the mass of the block weights
  have hsum : ∀ y : P.g.Y, ∑ x : P.g.X, Real.exp (-(K.r / (4 * a)) *
      @dist _ (coarseMetric P.g.coarse).toDist (P.g.index x) y) ≤ N := by
    intro y
    have haR : (a : ℝ) ≤ 4 := by exact_mod_cast ha4
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have hrate : K.r / 16 ≤ K.r / (4 * a) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    have h1 := sum_block_le P.g P.legal (fun Y => Real.exp (-(K.r / (4 * a)) * siteDist Y y))
      (fun _ => Real.exp_nonneg _)
    refine h1.trans (le_trans ?_ (le_max_right _ _))
    rw [hPL]
    refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun Y _ => ?_)
      (hmass P.g.coarse y)) (by positivity)
    rw [Bg.PathGeometry.dist_comm Y y, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hrate) (Nat.cast_nonneg _)
  have hmain := @CompactMinimumTools.composition_decay P.g.X P.g.Y (Amb (d+1)) ℝ P.Par _ _
    (coarseMetric P.g.coarse) _ _ _ _ _ _ a ha P.g.index (fun i => P.lab (J i)) P.p₀ f' g'
    (fun i => P.τ • P.dir (J i)) hf' hg' K.r B' Co N hr hB1 hCo0 hN1 hsum houter hinner u v
  have hlhs : iteratedFDeriv ℝ a (f' ∘ g') P.p₀ (fun i => P.τ • P.dir (J i)) =
      (P.τ ^ 4)⁻¹ • (P.τ ^ a • P.Q.jet P.incomingTerm J) := by
    have h1 : ContDiffAt ℝ a P.incomingTerm P.p₀ := JetData.contDiffAt_of (Q := P.Q) hsmooth a
    rw [hcomp, iteratedFDeriv_const_smul_apply' h1, smul_apply]
    congr 1
    rw [ContinuousMultilinearMap.map_smul_univ (iteratedFDeriv ℝ a P.incomingTerm P.p₀)
      (fun _ => P.τ) (fun i => P.dir (J i)), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  have hτa : 0 ≤ (P.τ ^ 4)⁻¹ * P.τ ^ a :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hτ.le _)) (pow_nonneg hτ.le _)
  have hsc : (P.τ ^ 4)⁻¹ * P.τ ^ a * P.τ ^ (4 - a) = 1 := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' ha4, inv_mul_cancel₀ (pow_ne_zero _ hτ0)]
  rw [hlhs, smul_smul, norm_smul, Real.norm_of_nonneg hτa] at hmain
  set E : ℝ := Real.exp (-(K.r / 16) * P.dist (P.lab (J u)) (P.lab (J v))) with hE
  have hbound : (P.τ ^ 4)⁻¹ * P.τ ^ a * ‖P.Q.jet P.incomingTerm J‖ ≤ T a * E := by
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (hT a))
    have haR : (a : ℝ) ≤ 4 := by exact_mod_cast ha4
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have hrate : K.r / 16 ≤ K.r / (4 * a) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (Nat.cast_nonneg _))
  have hTa : T a ≤ ∑ a ∈ Finset.range 5, T a :=
    Finset.single_le_sum (fun a _ => hT a) (Finset.mem_range.mpr (by omega))
  calc ‖P.Q.jet P.incomingTerm J‖
      = ((P.τ ^ 4)⁻¹ * P.τ ^ a * ‖P.Q.jet P.incomingTerm J‖) * P.τ ^ (4 - a) := by
        linear_combination (-‖P.Q.jet P.incomingTerm J‖) * hsc
    _ ≤ (T a * E) * P.τ ^ (4 - a) := mul_le_mul_of_nonneg_right hbound (pow_nonneg hτ.le _)
    _ ≤ ((∑ a ∈ Finset.range 5, T a) * E) * P.τ ^ (4 - a) := by
        gcongr
    _ = (∑ a ∈ Finset.range 5, T a) * P.τ ^ (4 - a) * E := by ring

end Pt

end SigmaModel.ConditionalTaylor
