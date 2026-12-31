module

public import SigmaModel.Statements.Moves.EndpointSelectors
public import SigmaModel.Proofs.Compact.PassExtension.Calculus
public import SigmaModel.Proofs.Compact.PassExtension.Counts
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Proofs.Compact.PassExtension.JetCalculus
public import SigmaModel.Proofs.Compact.LocalCentres.Rotation
public import SigmaModel.Proofs.Moves.RatioJets.Smooth

/-!
`CompactEndpointPasses` (P2:L1463–1480, L1760): the prescribed passes at the two ends are smooth,
local, rotation invariant and have jets bounded uniformly in the volume and polynomially in `b`.
Each pass factor is constant near chord zero, so it is a smooth function of the chord vector.
-/

public section

open SigmaModel.Compact SigmaModel.LiftFlatScore Set Filter

namespace SigmaModel.CompactEndpointPasses

variable {n : ℕ}

/-- The chord vector of two sites, read from ambient spins. -/
private noncomputable def diff {X : Type*} (a c : X) (w : X → Amb n) : Amb n :=
  hat (w a) - hat (w c)

private theorem diff_smooth {X : Type*} [Fintype X] (a c : X) (w : X → Amb n)
    (hw : ∀ i, w i ≠ 0) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (diff a c) w :=
  ((CompactPass.hat_at (hw a)).comp w (contDiff_apply ℝ (Amb n) a).contDiffAt).sub
    ((CompactPass.hat_at (hw c)).comp w (contDiff_apply ℝ (Amb n) c).contDiffAt)

/-- Jets of the chord vector at unit spins, uniformly in the set of sites. -/
private theorem diff_jets (n : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (X : Type) [Fintype X]
    (w : X → Amb n), (∀ i, ‖w i‖ = 1) → ∀ a c, JetAt 9 (diff a c) w B := by
  obtain ⟨C, hC, h⟩ := Tools.jetAt_normalize_annulus (b := 1) 9 (a := 1 / 2) (by norm_num)
  refine ⟨C + C, by linarith, fun X _ w hw a c => ?_⟩
  have hw' : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hw i).le
  have hhat (i : X) : JetAt 9 (fun z : X → Amb n => hat (z i)) w C := by
    let L : (X → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj i
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun z => by simpa [L] using norm_le_pi_norm z i
    have hp : JetAt 9 (fun z : X → Amb n => z i) w 1 :=
      (JetAt.linear (r := 9) L w).mono (by simpa [max_eq_left hw'] using hL)
    have h' := h hp (by rw [hw i]; norm_num) (hw i).le
    unfold hat
    simpa using h'
  exact (hhat a).sub (hhat c)

private theorem chord_unit {R : ℕ} {Y : Type} (w : Site R R ⊕ Y → Amb n) (hw : ∀ i, w i ≠ 0)
    (e : Bond R) :
    chord (splitState (fun x => unitSpin (w x) (hw x))).1 e =
      ‖diff (.inl e.1) (.inl e.tip) w‖ := by
  simp [chord, splitState, unitSpin, diff]

/-- A smooth function of one chord vector gives a pass with volume-independent jets. -/
private theorem bond_smoothBound {R : ℕ} [NeZero R] {F : Config (Site R R ⊕ Empty) n → ℝ}
    {f : Amb n → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) {a c : Site R R ⊕ Empty} {M : ℝ}
    (heq : ∀ w : Site R R ⊕ Empty → Amb n, ∀ hw : ∀ i, w i ≠ 0,
      F (fun x => unitSpin (w x) (hw x)) = f (diff a c w))
    (hb : ∀ w : Site R R ⊕ Empty → Amb n, (∀ i, ‖w i‖ = 1) → JetAt 9 (f ∘ diff a c) w M) :
    smoothBound F 9 M :=
  CompactPassRatioJets.smoothBound_of_formula (G := f ∘ diff a c) heq
    (fun w hw => hf.contDiffAt.comp w (diff_smooth a c w hw))
    fun w hw => (hb w hw).norm_le

/-- A smooth cutoff of a weighted sum of one smooth function of chord vectors. -/
private theorem sum_smoothBound {X ι : Type} [Fintype X] (s : Finset ι) (c : ι → ℝ)
    (a₁ a₂ : ι → X) {φ : Amb n → ℝ} {ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    {F : Config X n → ℝ} {t C K M A : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (heq : ∀ w : X → Amb n, ∀ hw : ∀ x, w x ≠ 0,
      F (fun x => unitSpin (w x) (hw x)) =
        ψ (t * ∑ i ∈ s, c i • φ (diff (a₁ i) (a₂ i) w)))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hsum : ∑ i ∈ s, c i ≤ M)
    (hjet : ∀ i (w : X → Amb n), (∀ x, ‖w x‖ = 1) → JetAt 9 (diff (a₁ i) (a₂ i)) w A)
    (hcomp : ∀ i (w : X → Amb n), JetAt 9 (diff (a₁ i) (a₂ i)) w A →
      JetAt 9 (φ ∘ diff (a₁ i) (a₂ i)) w K)
    (hout : ∀ (u : (X → Amb n) → ℝ) (w : X → Amb n), JetAt 9 u w (t * (M * K)) →
      JetAt 9 (ψ ∘ u) w C) :
    smoothBound F 9 C := by
  have hS : ∀ w : X → Amb n, (∀ x, w x ≠ 0) → ContDiffAt ℝ (↑(⊤ : ℕ∞))
      (fun v => ∑ i ∈ s, c i • φ (diff (a₁ i) (a₂ i) v)) w := by
    intro w hw
    refine ContDiffAt.sum fun i _ => ContDiffAt.const_smul (c i) ?_
    have h : ContDiffAt ℝ (↑(⊤ : ℕ∞)) φ (diff (a₁ i) (a₂ i) w) := hφ.contDiffAt
    exact h.comp w (diff_smooth _ _ w hw)
  refine CompactPassRatioJets.smoothBound_of_formula
    (G := fun w => ψ (t * ∑ i ∈ s, c i • φ (diff (a₁ i) (a₂ i) w))) heq
    (fun w hw => hψ.contDiffAt.comp w (contDiffAt_const.mul (hS w hw))) fun w hw => ?_
  have hj := CompactPass.weighted_sum_jet s c (fun i => φ ∘ diff (a₁ i) (a₂ i)) w K M hK hc hsum
    fun i _ => hcomp i w (hjet i w hw)
  exact (hout _ w (CompactPass.scale_jet hj t (abs_of_nonneg ht).le)).norm_le

/-- The initial bond pass has jets of order `b ^ 9`. -/
private theorem initial_bond (n : ℕ) (d : Tests) (hd : d.Valid) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (R : ℕ) [NeZero R] (b : ℝ), 1 ≤ b → ∀ e : Bond R,
      smoothBound ((initialPassData d b : PassData (Site R R) Empty (Site R R)
        (InitialLabel R) n).pass (.inl e) ∘ splitState) 9 (M * b ^ 9) := by
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hζ : 0 < d.ζ := hd.2.2.1
  have hζ1 : d.ζ ≤ 1 := hd.2.2.2.1
  obtain ⟨A, hA, hdiff⟩ := diff_jets n
  have hsm := CompactPass.penalty_norm_smooth d hδ n
  obtain ⟨K, hK, hpen⟩ := CompactPass.uniform_comp (fun z : Amb n => d.B d.δ ‖z‖) hsm A
  have h9 : (1 : ℝ) ≤ (Nat.factorial 9 : ℕ) := by exact_mod_cast Nat.factorial_pos 9
  refine ⟨(Nat.factorial 9 : ℕ) * K ^ 9,
    one_le_mul_of_one_le_of_one_le h9 (one_le_pow₀ hK), fun R _ b hb e => ?_⟩
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  refine bond_smoothBound (a := .inl e.1) (c := .inl e.tip)
    (f := fun z : Amb n => Real.exp (-b * d.ζ * d.B d.δ ‖z‖))
    (contDiff_const.mul hsm).exp (fun w hw => ?_) fun w hw => ?_
  · simp only [Function.comp_apply, initialPassData, Tests.initialPass, chord_unit w hw e]
  have h := Tools.jetAt_exp ((hpen _ w (hdiff _ w hw (.inl e.1) (.inl e.tip))).smul
    (-b * d.ζ))
  refine h.mono ?_
  have hbz : ‖-b * d.ζ‖ ≤ b := by
    rw [neg_mul, norm_neg, Real.norm_of_nonneg (mul_nonneg hb0 hζ.le)]
    exact mul_le_of_le_one_right hb0 hζ1
  have hmax : max 1 (‖-b * d.ζ‖ * K) ≤ K * b := by
    refine max_le (one_le_mul_of_one_le_of_one_le hK hb) ?_
    rw [mul_comm K b]
    exact mul_le_mul_of_nonneg_right hbz (zero_le_one.trans hK)
  have hexp : Real.exp (-b * d.ζ * d.B d.δ ‖diff (Sum.inl e.1) (Sum.inl e.tip) w‖) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ?_
      (Compact.penalty_nonneg d hδ))
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hb0 hζ.le)
  calc _ ≤ (Nat.factorial 9 : ℕ) * 1 * (K * b) ^ 9 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
          (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hmax 9)
          (pow_nonneg (zero_le_one.trans (le_max_left _ _)) 9)
          (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
    _ = _ := by ring

/-- The pass of a centre has jets bounded independently of the volume and of `b`. -/
private theorem initial_centre (n : ℕ) (d : Tests) (hd : d.Valid) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (R : ℕ) [NeZero R] (b : ℝ) (x : Site R R),
      smoothBound ((initialPassData d b : PassData (Site R R) Empty (Site R R)
        (InitialLabel R) n).pass (.inr x) ∘ splitState) 9 M := by
  have hε : 0 < d.ε := hd.2.2.2.2.2.2.2.2.2.2.2.1
  have hrate : 0 < d.rate := hd.2.2.2.2.2.2.2.2.1
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  obtain ⟨A, hA, hdiff⟩ := diff_jets n
  have hsm := CompactPass.cutoff_norm_smooth d hε n
  obtain ⟨K, hK, hcut⟩ := CompactPass.uniform_comp
    (fun z : Amb n => ‖z‖ ^ p * (1 - d.chordCut.f ‖z‖)) hsm A
  let N : ℕ := 2 * (2 * (d.rcut + 1) + 1) ^ 2
  obtain ⟨P, hP, hprof⟩ := CompactPass.uniform_comp d.cut.f d.cut.smooth ((1 / d.T) * (N * K))
  refine ⟨P, hP, fun R _ b x => ?_⟩
  have hcount : (Finset.univ.filter fun e : Bond R => bondDistance x e ≤ d.rcut).card ≤ N :=
    (CompactPass.bond_count _ (ball x (d.rcut + 1)) fun e he => CompactPass.ball_of_dist
      (CompactPass.dist_to_bond_ends (Finset.mem_filter.mp he).2).1).trans
      (Nat.mul_le_mul_left _ (CompactPass.ball_card _ _))
  refine sum_smoothBound (t := 1 / d.T) (M := N) (K := K) (A := A)
    (Finset.univ.filter fun e : Bond R => bondDistance x e ≤ d.rcut)
    (fun e => Real.exp (-d.rate * bondDistance x e)) (fun e => .inl e.1) (fun e => .inl e.tip)
    hsm d.cut.smooth (one_div_nonneg.mpr hT.le) (zero_le_one.trans hK) (fun w hw => ?_)
    (fun _ _ => Real.exp_nonneg _) ?_ (fun e w hw => hdiff _ w hw _ _)
    (fun _ w h => hcut _ w h) fun u w h => hprof u w h
  · change d.cut.f (d.Ezero (splitState (fun x => unitSpin (w x) (hw x))).1 x / d.T) = _
    rw [one_div, inv_mul_eq_div, Tests.Ezero, Finset.sum_filter]
    congr 2
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [chord_unit w hw e, smul_eq_mul, mul_assoc]
    · rfl
  calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun e : Bond R => bondDistance x e ≤ d.rcut), (1 : ℝ) :=
        Finset.sum_le_sum fun e _ => Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (Nat.cast_nonneg _))
    _ = ((Finset.univ.filter fun e : Bond R => bondDistance x e ≤ d.rcut).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := Nat.cast_le.mpr hcount

/-- A terminal pass with one fixed divisor has volume-independent jets. -/
private theorem terminal_divisor (n : ℕ) (d : Tests) (hd : d.Valid) (cut : PassProfile 1 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (R : ℕ) [NeZero R] (e : Bond R)
      (F : Config (Site R R ⊕ Empty) n → ℝ),
      (∀ q, F q = cut.f (d.mesh * chord (splitState q).1 e / a)) → smoothBound F 9 M := by
  have hm : (0 : ℝ) < d.mesh := by exact_mod_cast hd.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨A, hA, hdiff⟩ := diff_jets n
  have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : Amb n => cut.f (d.mesh * ‖z‖ / a)) := by
    refine CompactPass.smooth_norm_flat (f := fun t => cut.f (d.mesh * t / a))
      (cut.smooth.comp ((contDiff_const.mul contDiff_id).div_const a))
      (r := a / d.mesh) (div_pos ha hm) (c := 1) fun t _ ht => cut.one _ ?_
    rw [div_le_one ha, mul_comm]
    exact ((lt_div_iff₀ hm).mp ht).le
  obtain ⟨M, hM, hcomp⟩ := CompactPass.uniform_comp _ hsm A
  refine ⟨M, hM, fun R _ e F hF => ?_⟩
  refine bond_smoothBound (a := .inl e.1) (c := .inl e.tip)
    (f := fun z : Amb n => cut.f (d.mesh * ‖z‖ / a)) hsm (fun w hw => ?_)
    fun w hw => hcomp _ w (hdiff _ w hw _ _)
  rw [hF, chord_unit w hw e]

private theorem chord_agree {R : ℕ} {q q' : Config (Site R R) n} {e : Bond R}
    (h₁ : q e.1 = q' e.1) (h₂ : q e.tip = q' e.tip) : chord q e = chord q' e := by
  rw [chord, chord, h₁, h₂]

end SigmaModel.CompactEndpointPasses

namespace SigmaModel

open CompactEndpointPasses in
theorem CompactEndpointPasses.proof : CompactEndpointPasses.Stmt := by
  intro n _ d hd cut a₂ ha₂
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hζ : 0 < d.ζ := hd.2.2.1
  obtain ⟨M₁, hM₁, h₁⟩ := initial_bond n d hd
  obtain ⟨M₂, hM₂, h₂⟩ := initial_centre n d hd
  obtain ⟨M₃, hM₃, h₃⟩ := terminal_divisor n d hd cut 8 (by norm_num)
  obtain ⟨M₄, hM₄, h₄⟩ := terminal_divisor n d hd cut a₂ (by linarith)
  let C : ℝ := max (max M₁ M₂) (max (max M₃ M₄) 9)
  have hC1 : M₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : M₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : M₃ ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC4 : M₄ ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC9 : (9 : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 1 ≤ C := hM₁.trans hC1
  refine ⟨C, hC, fun R _ _ b hb => ?_⟩
  have hpow : b ^ 9 ≤ b ^ C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb (by exact_mod_cast hC9)
  have hmono : ∀ {F : Config (Site R R ⊕ Empty) n → ℝ} {M : ℝ},
      smoothBound F 9 M → M ≤ C * b ^ C → smoothBound F 9 (C * b ^ C) :=
    fun h hM => ⟨h.1, fun q k hk => (h.2 q k hk).trans hM⟩
  have hconst : ∀ M ≤ C, M ≤ C * b ^ C := fun M hM => hM.trans
    (le_mul_of_one_le_right (zero_le_one.trans hC)
      (Real.one_le_rpow hb (zero_le_one.trans hC)))
  have hone : ∀ x : Site R R, ∀ r : ℕ, x ∈ ball x r := fun x r =>
    CompactPass.ball_of_dist (by simp [siteDist])
  have htip : ∀ e : Bond R, ∀ r : ℕ, 1 ≤ r → e.tip ∈ ball e.1 r := fun e r hr =>
    CompactPass.ball_of_dist ((Bg.PathGeometry.dist_step_le e).trans hr)
  constructor
  · intro j
    cases j with
    | inl e =>
      refine ⟨fun r => ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩, fun a r => ?_, ?_, ?_⟩
      · rw [neg_mul, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (zero_le_one.trans hb) hζ.le)
          (Compact.penalty_nonneg d hδ))
      · simp [initialPassData, Tests.initialPass, CompactLocalCentres.chord_rotate]
      · exact hmono (h₁ R b hb e) (mul_le_mul hC1 hpow (by positivity) (zero_le_one.trans hC))
      · intro r r' hq _
        have h := chord_agree (hq e.1 (hone _ _)) (hq e.tip (htip e _ (by omega)))
        simp only [initialPassData, Tests.initialPass, h]
    | inr x =>
      refine ⟨fun r => d.cut.bounds _, fun a r => ?_, hmono (h₂ R b x) (hconst _ hC2), ?_⟩
      · simp [initialPassData, Tests.initialPass, Tests.χ, Tests.Ezero,
          CompactLocalCentres.chord_rotate]
      · intro r r' hq _
        have h : d.Ezero r.1 x = d.Ezero r'.1 x := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with he
          · obtain ⟨ht₁, ht₂⟩ := CompactPass.dist_to_bond_ends he
            rw [chord_agree (hq e.1 (CompactPass.ball_of_dist ht₁))
              (hq e.tip (CompactPass.ball_of_dist ht₂))]
          · rfl
        simp only [initialPassData, Tests.initialPass, Tests.χ, h]
  · intro e
    refine ⟨fun r => cut.bounds _, fun a r => ?_, ?_, ?_⟩
    · simp [terminalPassData, terminalPass, CompactLocalCentres.chord_rotate]
    · by_cases hy : (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis d.mesh R
      · refine hmono (h₃ R e _ fun q => ?_) (hconst _ hC3)
        simp only [Function.comp_apply, terminalPassData, terminalPass, ite_eq_left hy]
      · refine hmono (h₄ R e _ fun q => ?_) (hconst _ hC4)
        simp only [Function.comp_apply, terminalPassData, terminalPass, ite_eq_right hy]
    · intro r r' hq _
      have h := chord_agree (hq e.1 (hone _ _)) (hq e.tip (htip e _ le_rfl))
      simp only [terminalPassData, terminalPass, h]

end SigmaModel
