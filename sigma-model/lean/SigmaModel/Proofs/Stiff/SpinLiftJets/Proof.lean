module

public import SigmaModel.Proofs.Stiff.SpinLiftJets.Composite
public import SigmaModel.Proofs.Stiff.Taylor.Quartic

/-!
# SpinLiftJets (P2:L2465, L2643)

A function of the two fields with bounded joint derivatives keeps its size and its decay after the
composition with `q(V', z)`. The derivative of the composite is expanded by the Faa di Bruno
formula. Each block derivative of the spins is expanded over the sites; the decay of the joint
derivative of `F` and that of the spins together give the decay between the labels, and what is
left of the second decay sums over the sites.
-/

public section

namespace SigmaModel.SpinLiftJets

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalTaylor
open SigmaModel.ConditionalTaylor (JetData)

variable {K : Consts} {d : ℕ} (P : Pt K d)

/-- A decaying function of the block sums over all fine and coarse sites. -/
theorem sum_sites_le {L : ℕ} (hL : P.g.L = L) {r S : ℝ}
    (hS : ∀ Y₀ : P.g.Y, ∑ Y, Real.exp (-r * P.dist Y₀ Y) ≤ S) (Y₀ : P.g.Y) :
    ∑ s : P.g.X ⊕ P.g.Y, Real.exp (-r * P.dist (blockLabel P.g s) Y₀) ≤
      (((L : ℝ) + 1) ^ 2 + 1) * S := by
  have hY : ∑ Y : P.g.Y, Real.exp (-r * P.dist Y Y₀) ≤ S := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun Y _ => ?_) (hS Y₀)
    change Real.exp (-r * (siteDist Y Y₀ : ℝ)) = Real.exp (-r * (siteDist Y₀ Y : ℝ))
    rw [Bg.PathGeometry.dist_comm]
  have hX := sum_block_le P.g P.legal (fun Y => Real.exp (-r * P.dist Y Y₀))
    fun _ => Real.exp_nonneg _
  rw [hL] at hX
  rw [Fintype.sum_sum_type, add_mul, one_mul]
  exact add_le_add (hX.trans (mul_le_mul_of_nonneg_left hY (by positivity))) hY

/-- The decay between the labels, from the decay of `F` and of the spins. -/
theorem diam_le {σ : ℝ} (hσ : Adm P σ) (hm : 1 ≤ P.m) (c : OrderedFinpartition P.m)
    (t : Fin c.length → P.g.X ⊕ P.g.Y) :
    (Compact.diameter (blockLabel P.g ∘ P.I) : ℝ) ≤
      (Compact.diameter (blockLabel P.g ∘ t) : ℝ) +
        2 * ∑ b, (Qs P hσ).reach (blockLabel P.g (t b)) (c.emb b) := by
  have : Nonempty (Fin P.m) := ⟨⟨0, by omega⟩⟩
  set R : Fin c.length → ℝ := fun b => (Qs P hσ).reach (blockLabel P.g (t b)) (c.emb b) with hR
  have hR0 (b) : 0 ≤ R b := JetData.reach_nonneg _
  have hnear (i : Fin P.m) : ∃ b, P.dist (blockLabel P.g (t b)) (P.lab i) ≤ ∑ b, R b := by
    obtain ⟨⟨b, k⟩, h⟩ := c.equivSigma.surjective i
    refine ⟨b, ?_⟩
    have h1 : P.dist (blockLabel P.g (t b)) (P.lab (c.emb b k)) ≤ R b :=
      JetData.le_reach (Q := Qs P hσ) (z := blockLabel P.g (t b)) (c.emb b) k
    have h2 : c.emb b k = i := h
    rw [h2] at h1
    exact h1.trans (Finset.single_le_sum (fun b _ => hR0 b) (Finset.mem_univ b))
  obtain ⟨⟨u, w⟩, hmax⟩ := Finite.exists_max fun q : Fin P.m × Fin P.m =>
    siteDist (P.lab q.1) (P.lab q.2)
  have hdiam : Compact.diameter (blockLabel P.g ∘ P.I) ≤ siteDist (P.lab u) (P.lab w) :=
    ciSup_le fun i => ciSup_le fun j => hmax (i, j)
  obtain ⟨b, hb⟩ := hnear u
  obtain ⟨b', hb'⟩ := hnear w
  have htri : siteDist (P.lab u) (P.lab w) ≤
      siteDist (blockLabel P.g (t b)) (P.lab u) +
        siteDist (blockLabel P.g (t b)) (blockLabel P.g (t b')) +
        siteDist (blockLabel P.g (t b')) (P.lab w) := by
    refine (Bg.PathGeometry.dist_triangle _ (blockLabel P.g (t b')) _).trans
      (add_le_add ?_ le_rfl)
    refine (Bg.PathGeometry.dist_triangle _ (blockLabel P.g (t b)) _).trans_eq ?_
    rw [Bg.PathGeometry.dist_comm (P.lab u)]
  have hmid : siteDist (blockLabel P.g (t b)) (blockLabel P.g (t b')) ≤
      Compact.diameter (blockLabel P.g ∘ t) :=
    siteDist_le_diameter (blockLabel P.g ∘ t) b b'
  have h := (Nat.cast_le (α := ℝ)).mpr (hdiam.trans (htri.trans
    (add_le_add (add_le_add le_rfl hmid) le_rfl)))
  push_cast at h
  change (siteDist (blockLabel P.g (t b)) (P.lab u) : ℝ) ≤ ∑ b, R b at hb
  change (siteDist (blockLabel P.g (t b')) (P.lab w) : ℝ) ≤ ∑ b, R b at hb'
  linarith

/-- The bound for one ordered partition of the Faa di Bruno formula. -/
theorem term_bd {σ : ℝ} (hσ : Adm P σ) (hm : 1 ≤ P.m) (hm8 : P.m ≤ 8)
    {F : Config P.g.X (d+1) × Config P.g.Y (d+1) → ℝ} {X Y rate₁ ρ Cq M : ℝ} (hX : 0 ≤ X)
    (hF : FieldControl P.D.tests.τ F X Y rate₁)
    (r₀ : Config P.g.X (d+1) × Config P.g.Y (d+1))
    (hr₀ : r₀ ∈ (chart P.D.tests.τ ×ˢ chart (4 * P.D.tests.τ) :
      Set (Config P.g.X (d+1) × Config P.g.Y (d+1))))
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ rate₁) (hρr : ρ ≤ K.r / 4) (hCq : 0 ≤ Cq)
    (c : OrderedFinpartition P.m) (u : Fin c.length → P.g.X ⊕ P.g.Y → Amb (d+1))
    (hu : ∀ b s, ‖u b s‖ ≤ (Qs P hσ).env (blockLabel P.g s) 0 Cq 0 (c.emb b))
    (hM : ∀ Y₀ : P.g.Y,
      ∑ s : P.g.X ⊕ P.g.Y, Real.exp (-(K.r / 2) * P.dist (blockLabel P.g s) Y₀) ≤ M) :
    ‖iteratedFDeriv ℝ c.length (normalizedExtension (F ∘ splitState))
        (fun s => (joinState r₀ s : Amb (d+1))) u‖ ≤
      X * (σ ^ P.m)⁻¹ * Real.exp (-ρ * Compact.diameter (blockLabel P.g ∘ P.I)) *
        (Cq * M) ^ c.length := by
  set R : Fin c.length → P.g.X ⊕ P.g.Y → ℝ := fun b s =>
    (Qs P hσ).reach (blockLabel P.g s) (c.emb b) with hR
  set D : ℝ := (Compact.diameter (blockLabel P.g ∘ P.I) : ℝ) with hD
  have hk : 1 ≤ c.length := c.length_pos (by omega)
  have hk8 : c.length ≤ 8 := c.length_le.trans hm8
  have hH := norm_apply_le_sum_single
    (iteratedFDeriv ℝ c.length (normalizedExtension (F ∘ splitState))
      (fun s => (joinState r₀ s : Amb (d+1))))
    (fun t => X * Real.exp (-rate₁ * Compact.diameter (blockLabel P.g ∘ t)))
    (fun t v hv => (hF.2 r₀ hr₀ c.length hk hk8 t v hv).1) u
  refine hH.trans ?_
  have hsum : ∑ b, c.partSize b = P.m := by
    have h := Fintype.card_congr c.equivSigma
    simpa [Fintype.card_sigma] using h
  have hσ0 : ∏ b : Fin c.length, (σ ^ c.partSize b)⁻¹ = (σ ^ P.m)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have henv (b : Fin c.length) (s : P.g.X ⊕ P.g.Y) :
      ‖u b s‖ ≤ Cq * (σ ^ c.partSize b)⁻¹ * Real.exp (-K.r * R b s) := by
    refine (hu b s).trans_eq ?_
    unfold JetData.env JetData.wt
    rw [zero_sub, zpow_neg, zpow_natCast]
    exact congrArg (fun t => Cq * (σ ^ c.partSize b)⁻¹ * Real.exp (-K.r * t))
      (max_eq_right (JetData.reach_nonneg (Q := Qs P hσ) (c.emb b)))
  have hσpos (n : ℕ) : 0 ≤ (σ ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg hσ.pos.le _)
  have hterm (t : Fin c.length → P.g.X ⊕ P.g.Y) :
      X * Real.exp (-rate₁ * Compact.diameter (blockLabel P.g ∘ t)) * ∏ b, ‖u b (t b)‖ ≤
        X * (σ ^ P.m)⁻¹ * Real.exp (-ρ * D) *
          (Cq ^ c.length * ∏ b, Real.exp (-(K.r / 2) * R b (t b))) := by
    have hprod : ∏ b, ‖u b (t b)‖ ≤
        Cq ^ c.length * (σ ^ P.m)⁻¹ * Real.exp (-K.r * ∑ b, R b (t b)) := by
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun b _ => henv b (t b)).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hσ0, ← Real.exp_sum, ← Finset.mul_sum]
    have hexp : Real.exp (-rate₁ * Compact.diameter (blockLabel P.g ∘ t)) *
        Real.exp (-K.r * ∑ b, R b (t b)) ≤
          Real.exp (-ρ * D) * ∏ b, Real.exp (-(K.r / 2) * R b (t b)) := by
      rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hS : 0 ≤ ∑ b, R b (t b) := Finset.sum_nonneg fun _ _ => JetData.reach_nonneg _
      have hd : D ≤ Compact.diameter (blockLabel P.g ∘ t) + 2 * ∑ b, R b (t b) :=
        diam_le P hσ hm c t
      have h1 := mul_le_mul_of_nonneg_left hd hρ
      have h2 := mul_le_mul_of_nonneg_right hρ₁
        (Nat.cast_nonneg (α := ℝ) (Compact.diameter (blockLabel P.g ∘ t)))
      have h3 := mul_le_mul_of_nonneg_right hρr hS
      linarith
    refine (mul_le_mul_of_nonneg_left hprod
      (mul_nonneg hX (Real.exp_nonneg _))).trans ?_
    refine le_of_eq_of_le (b := X * (σ ^ P.m)⁻¹ * Cq ^ c.length *
      (Real.exp (-rate₁ * Compact.diameter (blockLabel P.g ∘ t)) *
        Real.exp (-K.r * ∑ b, R b (t b)))) (by ring) ?_
    refine (mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (mul_nonneg hX (hσpos _)) (pow_nonneg hCq _))).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun t _ => hterm t).trans ?_
  rw [← Finset.mul_sum, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg hX (hσpos _)) (Real.exp_nonneg _))
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hCq _)
  rw [← Fintype.prod_sum fun b s => Real.exp (-(K.r / 2) * R b s)]
  have hb (b : Fin c.length) : ∑ s, Real.exp (-(K.r / 2) * R b s) ≤ M := by
    refine (Finset.sum_le_sum fun s _ => Real.exp_le_exp.mpr ?_).trans
      (hM (P.lab (c.emb b ⟨0, c.partSize_pos b⟩)))
    refine mul_le_mul_of_nonpos_left ?_ (by linarith [K.r_nonneg])
    exact JetData.le_reach (Q := Qs P hσ) (z := blockLabel P.g s) (c.emb b)
      ⟨0, c.partSize_pos b⟩
  refine (Finset.prod_le_prod₀ (fun b _ => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
    fun b _ => hb b).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The constant of the composition. -/
noncomputable def bigConst (Cq M : ℝ) : ℝ :=
  (∑ a ∈ Finset.range 9, (Fintype.card (OrderedFinpartition a) : ℝ)) * max 1 (Cq * M) ^ 8 + 1

/-- The sum of the Faa di Bruno terms. -/
theorem sum_partitions_le (hm8 : P.m ≤ 8) {Cq M B : ℝ} (hB : 0 ≤ B) (hCM : 0 ≤ Cq * M)
    (T : OrderedFinpartition P.m → ℝ) (hT : ∀ c, T c ≤ B * (Cq * M) ^ c.length) :
    ∑ c, T c ≤ bigConst Cq M * B := by
  have h1 : (1 : ℝ) ≤ max 1 (Cq * M) := le_max_left _ _
  have hterm (c : OrderedFinpartition P.m) : T c ≤ B * max 1 (Cq * M) ^ 8 :=
    (hT c).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hCM (le_max_right 1 _) _).trans
        (pow_le_pow_right₀ h1 (c.length_le.trans hm8))) hB)
  refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (OrderedFinpartition P.m) : ℝ) ≤
      ∑ a ∈ Finset.range 9, (Fintype.card (OrderedFinpartition a) : ℝ) :=
    Finset.single_le_sum (f := fun a => (Fintype.card (OrderedFinpartition a) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  refine (mul_le_mul_of_nonneg_right hcard
    (mul_nonneg hB (pow_nonneg (zero_le_one.trans h1) _))).trans ?_
  refine le_of_eq_of_le (b := ((∑ a ∈ Finset.range 9,
    (Fintype.card (OrderedFinpartition a) : ℝ)) * max 1 (Cq * M) ^ 8) * B) (by ring) ?_
  exact mul_le_mul_of_nonneg_right
    (show _ ≤ bigConst Cq M from le_add_of_nonneg_right zero_le_one) hB

/-- The bound of the jet of the composite at one base point. -/
theorem main_bound (d : ℕ) (K : Consts) (hr : 0 < K.r) (rate₁ : ℝ) (hrate : 0 < rate₁)
    (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Pt K d, P.g.L = L → 1 ≤ P.m → P.m ≤ 8 →
      ∀ (F : Config P.g.X (d+1) × Config P.g.Y (d+1) → ℝ) (X Y : ℝ), 0 ≤ X →
        FieldControl P.D.tests.τ F X Y rate₁ →
        |conditionalJet (P.D.spinLift P.V P.E F) P.V P.z P.I P.v| ≤
          C * X * cutLoss P.D.tests.τ P.z P.I *
            Real.exp (-(min K.r rate₁ / 4) * Compact.diameter (blockLabel P.g ∘ P.I)) := by
  obtain ⟨Cs, hCs, hq⟩ := qx_bd d K.χ K rfl
  obtain ⟨S, hS0, hS⟩ := CompactForce.radial_moment (K.r / 2) (by positivity) 0
  set Cq : ℝ := max Cs 1 with hCqdef
  set M : ℝ := (((L : ℝ) + 1) ^ 2 + 1) * S with hMdef
  have hCq : 0 ≤ Cq := zero_le_one.trans (le_max_right _ _)
  have hCM : 0 ≤ Cq * M := mul_nonneg hCq (mul_nonneg (by positivity) hS0.le)
  have hC : 0 < bigConst Cq M := by
    unfold bigConst
    positivity
  refine ⟨bigConst Cq M, hC, fun P hL hm hm8 F X Y hX hF => ?_⟩
  set ρ : ℝ := min K.r rate₁ / 4 with hρdef
  have hρ : 0 ≤ ρ := div_nonneg (le_min hr.le hrate.le) (by norm_num)
  have hρ₁ : ρ ≤ rate₁ := by
    have h := min_le_right K.r rate₁
    linarith
  have hρr : ρ ≤ K.r / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  obtain ⟨σ, hσ, hcut⟩ := exists_scale P
  obtain ⟨r₀, hr₀, hΦ₀, hHs⟩ := base_point P hF
  have hqx := hq P σ hσ
  have hΦa : ContDiffAt ℝ P.m (Phi P) P.p₀ :=
    JetData.contDiffAt_of (Q := Qs P hσ) (Phi_smooth P hσ hqx) P.m
  have hM : ∀ Y₀ : P.g.Y,
      ∑ s : P.g.X ⊕ P.g.Y, Real.exp (-(K.r / 2) * P.dist (blockLabel P.g s) Y₀) ≤ M := by
    refine fun Y₀ => sum_sites_le P hL (fun Y₁ => ?_) Y₀
    have h := hS P.g.coarse Y₁
    simpa only [pow_zero, one_mul] using h
  set B : ℝ := X * (σ ^ P.m)⁻¹ *
    Real.exp (-ρ * Compact.diameter (blockLabel P.g ∘ P.I)) with hBdef
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg hX (inv_nonneg.mpr (pow_nonneg hσ.pos.le _))) (Real.exp_nonneg _)
  have hterm (c : OrderedFinpartition P.m) :
      ‖iteratedFDeriv ℝ c.length (normalizedExtension (F ∘ splitState)) (Phi P P.p₀)
        (fun b => iteratedFDeriv ℝ (c.partSize b) (Phi P) P.p₀ (fun k => P.dir (c.emb b k)))‖ ≤
        B * (Cq * M) ^ c.length := by
    rw [hΦ₀]
    exact term_bd P hσ hm hm8 hX hF r₀ hr₀ hρ hρ₁ hρr hCq c _ (block_bd P hσ hm8 hqx c) hM
  have he : iteratedFDeriv ℝ P.m (normalizedExtension (F ∘ splitState) ∘ Phi P) P.p₀
      (fun i => P.dir i) =
      ∑ c : OrderedFinpartition P.m,
        iteratedFDeriv ℝ c.length (normalizedExtension (F ∘ splitState)) (Phi P P.p₀)
          (fun b => iteratedFDeriv ℝ (c.partSize b) (Phi P) P.p₀
            (fun k => P.dir (c.emb b k))) := by
    rw [iteratedFDeriv_comp hHs hΦa (le_refl (P.m : WithTop ℕ∞))]
    simp only [FormalMultilinearSeries.taylorComp, sum_apply,
      FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeries]
    rfl
  rw [conditionalJet_eq, he, hcut, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ((sum_partitions_le P hm8 hB hCM _ hterm).trans_eq ?_)
  rw [hBdef]
  ring

end SigmaModel.SpinLiftJets

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor

/-- The composition with the spins keeps size and decay, P2:L2465, L2643. -/
theorem SpinLiftJets.proof : SpinLiftJets.Stmt := by
  intro d _ c B a _ hB ha trunc rate₁ hrate₁
  obtain ⟨S, _, hmom⟩ := CompactForce.radial_moment (a / 2) (by positivity) 2
  set r : ℝ := min (a / 8) (1 / 16) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  let K : Consts :=
    { B := B
      a := a
      S := max 1 S
      r := r
      χ := trunc
      B_pos := hB
      a_pos := ha
      S_pos := le_max_left _ _
      r_nonneg := hr0.le
      r_le := min_le_left _ _
      r_le' := min_le_right _ _
      moment := fun R _ x => (hmom R x).trans (le_max_right _ _) }
  refine ⟨min r rate₁ / 4, div_pos (lt_min hr0 hrate₁) (by norm_num), ?_⟩
  refine ⟨max 10 ⌈48 * B * max 1 S⌉₊, le_max_left _ _, fun L hL => ?_⟩
  obtain ⟨C, hC, hmain⟩ := SpinLiftJets.main_bound d K hr0 rate₁ hrate₁ L
  set BS : ℝ := B * max 1 S with hBS
  have hBS0 : 0 ≤ BS := mul_nonneg hB.le (zero_le_one.trans (le_max_left _ _))
  set Z : ℝ := 16 + 128 * BS + 128 * BS ^ 2 with hZ
  have hZ0 : 0 < Z := by positivity
  have hZ16 : 16 ≤ Z := by
    have := sq_nonneg BS
    linarith
  refine ⟨C, Z⁻¹, hC, inv_pos.mpr hZ0, inv_lt_one_of_one_lt₀ (by linarith), ?_⟩
  intro g hgL hg D hbump htr hτ hτ0 hprec F X Y hX hF V hV E hE z m hm1 hm8 I v hv
  obtain ⟨_, _, _, _, hsum, hpred⟩ := hprec
  have hL10 : 10 ≤ g.L := by
    rw [hgL]
    exact le_trans (le_max_left _ _) hL
  have hgrad : 48 * K.B * K.S ≤ g.L := by
    change 48 * B * max 1 S ≤ g.L
    rw [hgL]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_trans (le_max_right _ _) hL
  have hsmall : D.tests.τ * (16 + 128 * (K.B * K.S) + 128 * (K.B * K.S) ^ 2) ≤ 1 := by
    change D.tests.τ * Z ≤ 1
    have h := mul_le_mul_of_nonneg_right hτ0 hZ0.le
    rwa [inv_mul_cancel₀ hZ0.ne'] at h
  let P : Pt K d :=
    { g := g
      D := D
      V := V
      E := E
      legal := hg
      L10 := hL10
      grad := hgrad
      bump := hbump
      trunc := htr
      τ_pos := hτ
      τ_small := hsmall
      sum_one := hsum
      pred := hpred
      chartV := hV
      frame := hE
      z := z
      m := m
      I := I
      v := v
      unit := hv }
  exact hmain P hgL hm1 hm8 F X Y hX hF

end SigmaModel
