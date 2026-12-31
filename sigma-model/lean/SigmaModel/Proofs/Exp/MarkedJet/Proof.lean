module

public import SigmaModel.Proofs.Exp.MarkedJet.StepJet
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Obs.Window.Bounds
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-! # MarkedJet (l.exp.weights, L1566–L1577)

Use the assigned-energy gain, the fixed-input derivative budgets, and the large-step
absorption of the derivative cost. -/

public section

namespace SigmaModel

open Classical MarkedJets MarkedValue Bg
open scoped Matrix

private theorem weaken_disk {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {r : ℕ} {K K' δ κ : ℝ}
    (h : X.IsRegular r K δ κ true) (hle : K' ≤ K) : X.IsRegular r K' δ κ true := by
  refine { h with long := ?_ }
  intro z hz hp
  exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans (h.long z hz hp)

private theorem plane_coarse (g : StepGrid) : Periods.plane.IsCoarse g Periods.plane := by
  intro x
  constructor
  · intro hx
    change x = 0 at hx
    exact ⟨0, rfl, by simp [hx]⟩
  · rintro ⟨Y, hY, rfl⟩
    change Y = 0 at hY
    simp [hY, Periods.plane]

private abbrev energyQ (n : ℕ) : ℕ → ℝ → StepData → Prop :=
  Stepwise true n (fun {_} _ {G G'} _ _ _ K _ _ _ X =>
    ∀ (s : StepState n G G') (A : G' → Option Lattice),
      X.IsPlaced s → X.IsMarked s A → K⁻¹ * X.u ^ 2 * s.m.card ≤ X.unselected s A)

private abbrev squareQ (n : ℕ) : ℕ → ℝ → StepData → Prop :=
  Stepwise true n (fun {_} _ {G G'} _ _ m K _ _ _ X =>
    ∀ (s : StepState n G G') (o : G'), let U := wide X.g X.T' X.M 1 {o}
    U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
    (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ U →
      X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
    ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
      JetAt 8 X.u' (fun V => X.rowRest {s with V := V} h) s.V (K * X.big ^ m * X.u ^ 4))

private abbrev precisionQ : ℕ → ℝ → StepData → Prop :=
  fun _ K X => ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G)
    (T' : Periods G'), Periods.IsCoarse X.g T T' →
    IsWindowPrecision ((X.cutO.fold T T').gram T.step X.S.c₀) T.dist K⁻¹ K K⁻¹ X.range

private abbrev jetQ (n : ℕ) : ℕ → ℝ → StepData → Prop :=
  Stepwise true n (fun {_} _ {G G'} _ _ _ K _ _ _ X =>
    ∀ (s : StepState n G G') (act : Finset (EdgeOf G)) (A : G' → Option Lattice),
      (∀ Y k, A Y = some k → k ∈ X.g.block) → X.IsPlaced s → X.IsGoodAtMarks s →
      (hasOutput s.m → ∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k))) →
      ¬ hasOutput s.m → JetAt 8 X.u' (fun V => X.marked {s with V := V} act A) s.V
        (Real.exp (-X.p ^ 2 / K * s.m.card)))

private def windowBudget (Kp D a C r₀ : ℝ) : Prop :=
  ∀ (G : Type) [DecidableEq G] (P d : G → G → ℝ) (r : ℝ), IsSiteDist d D →
    r₀ ≤ r → IsWindowPrecision P d Kp⁻¹ Kp Kp⁻¹ r →
    ∀ S : Finset G, KernelLe d (2 * a) (windowCov P d S r 0) C C

private theorem exists_windowBudget {Kp D : ℝ} (hKp : 1 ≤ Kp) (hD : 0 < D) :
    ∃ a C r₀ : ℝ, 0 < a ∧ 0 < C ∧ windowBudget Kp D a C r₀ := by
  have hp : 0 < Kp := zero_lt_one.trans_le hKp
  obtain ⟨a, c, C, r₀, ha, hc, hC, hw⟩ :=
    WindowBounds.proof Kp⁻¹ Kp Kp⁻¹ D (inv_pos.mpr hp) hp (inv_pos.mpr hp) hD
  refine ⟨a, C, r₀, ha, hC, ?_⟩
  intro G _ P d r hd hr hP S
  simpa only [add_zero, div_one] using (hw G P d r hd hr hP S).1 0 le_rfl |>.1

private theorem block_count_bound {L : ℕ} {g : StepGrid} (hg : g.IsLawful)
    (hside : g.side ≤ 5 * L) : (Fintype.card g.block : ℝ) ≤ (20 * (L : ℝ) + 1) ^ 2 := by
  have hbox : (ObsEnergy.blockBox g.side).card = (4 * g.side + 1) ^ 2 := by
    simp [ObsEnergy.blockBox, Pi.card_Icc, Int.card_Icc]
    omega
  have h := ObsEnergy.block_card_le hg
  rw [hbox] at h
  exact (by exact_mod_cast h : (Fintype.card g.block : ℝ) ≤ (4 * (g.side : ℝ) + 1) ^ 2).trans
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast
      (show 4 * g.side + 1 ≤ 20 * L + 1 by omega)) _)

private theorem range_budget {X : StepData} {K r₀ : ℝ} {m : ℕ}
    (hK : 1000000000 ≤ K) (hr₀ : r₀ ≤ K)
    (h : X.IsLarge (m + 4) (1000 * K ^ 4)) : r₀ ≤ X.range := by
  have hM : (X.M : ℝ) < 100000 * ((X.range : ℝ) + 1) := by
    exact_mod_cast (show X.M < 100000 * (X.range + 1) by unfold StepData.range; omega)
  have hK₁ : 1 ≤ K := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hlarge : 100000 * (K + 1) ≤ 1000 * K ^ 4 := by
    have h₁ : 100 * (K + 1) ≤ K ^ 2 := by nlinarith
    have h₂ := pow_le_pow_right₀ hK₁ (by decide : 2 ≤ 4)
    linarith
  linarith [h.range.1]

private theorem upper_constants (S : Finset ℝ) :
    ∃ K : ℝ, 1000000000 ≤ K ∧ ∀ x ∈ S, x ≤ K := by
  let K := 1000000000 + ∑ x ∈ S, |x|
  refine ⟨K, ?_, ?_⟩
  · dsimp [K]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => abs_nonneg _)
  · intro x hx
    exact ((le_abs_self x).trans (Finset.single_le_sum (fun x _ => abs_nonneg x) hx)).trans
      (le_add_of_nonneg_left (by norm_num))

private theorem data_jet {n L k me ms : ℕ} {Cl : StepClass} {σ : ℕ → ℕ → ℝ}
    {a W Kc P H : ℝ} {X₀ : StepData}
    {K Ke Ks Kp D C acov Ccov r₀ Cexp : ℝ}
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (hX₀ : X₀.IsRegular Cl n L σ a W Kc P H k)
    (hK : 1000000000 ≤ K) (hKe : 1 ≤ Ke) (hKs : 1 ≤ Ks) (hKp : 1 ≤ Kp)
    (hEK : Ke ≤ K) (hSK : Ks ≤ K) (hKn : (n : ℝ) * Kp ≤ K)
    (hDK : D * 24 ^ 2 ≤ K) (hD : 0 < D) (hvolK : volumeConst n ≤ K)
    (hCK : C ≤ K) (hC : 0 ≤ C) (hKcK : Kc ≤ K) (hKc : 2 * C + 2 * W < Kc) (hW : 1 ≤ W)
    (hLK : (5 : ℝ) * L ≤ K) (hRK : Cl.R ≤ K)
    (hCol : Cl.B * (5 * (L : ℝ)) + Cl.B ≤ K)
    (hAffK : 4 + 4 * Cl.B + (20 * (L : ℝ) + 1) ^ 2 + Ccov ≤ K)
    (ha : 0 < acov) (hCcov : 0 < Ccov) (hr₀ : r₀ ≤ K)
    (hw : windowBudget Kp D acov Ccov r₀)
    (hC' : Cl.A 0 * (X₀.g.side : ℝ) ≤ C)
    (hd : ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (T : Periods G), IsSiteDist T.dist D)
    (hp : precisionQ 0 Kp X₀)
    (he : energyQ n me Ke X₀) (hs : squareQ n ms Ks X₀)
    (hscale : X₀.IsLarge (ms + 4) (1000 * K ^ 4))
    (hcut : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x : E) (B : ℝ) (f : E → ℝ) (a b : ℝ),
      K ≤ B → a < b → (b - a)⁻¹ ≤ B ^ 2 → JetPower 8 x B 4 f →
      JetPower 8 x B 74 (fun y => Bg.descendingCutoff a b (f y)))
    (hrec : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (B : ℝ) (x : E) (f : E → ℝ), K ≤ B → JetPower 8 x B 2 f →
      f x ∈ Set.Icc (-1 : ℝ) 1 → JetPower 8 x B 34 (safeReciprocal ∘ f))
    (hCexp : 0 < Cexp) (hCexpK : Cexp ≤ K)
    (hExp : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → ℝ) (x : E), ContDiffAt ℝ 8 f x →
      jetNorm 8 (Real.exp ∘ f) x ≤ Cexp * Real.exp (f x) *
        (1 + jetNorm 8 (fun z => f z - f x) x) ^ 8) :
    jetQ n ms (32 * K) X₀ := by
  classical
  intro 𝕜 _ G G' _ _ X r δ κ hData hReg
  subst X₀
  have hK₁ : 1 ≤ K := by linarith
  have he := he 𝕜 G G' X r δ κ rfl (weaken_disk hReg (by linarith))
  have hs := hs 𝕜 G G' X r δ κ rfl (weaken_disk hReg (by linarith))
  have hP := hp G G' X.T X.T' hReg.coarse
  have hP' := hp Lattice Lattice Periods.plane Periods.plane (plane_coarse X.g)
  have hlog := strength_log hX₀ hscale.normal.strength
  have hside : X.g.side ≤ 5 * L := by rcases hX₀.side with h | h <;> omega
  have hside' : (X.g.side : ℝ) ≤ 5 * L := by exact_mod_cast hside
  obtain ⟨ε, ker, cov, hS, hO, _⟩ := hX₀.kernels
  have hR' : X.S.rStar = Cl.R := by rw [hS]; rfl
  have hc₀' : X.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  have hd' : X.S.dStar = Cl.d := by rw [hS]; rfl
  have hR : 0 < X.S.rStar := by
    rw [hR']
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hCl.c_pos.le hn
    have hh' : 0 < 2 * Real.sqrt 2 := by positivity
    linarith [hCl.radius]
  have hex : X.O.IsExact unitStep unitStep X.S.c₀ := hc₀'.symm ▸ hO.exact
  have hc0 : 0 ≤ X.S.c₀ := by rw [hc₀']; linarith [hCl.d_lt, hCl.d_pos]
  have hc1 : X.S.c₀ ≤ 1 := hc₀'.symm ▸ hCl.c₀_lt.le
  have hds : 0 ≤ X.S.dStar := hd'.symm ▸ hCl.d_pos.le
  have hds1 : X.S.dStar ≤ 1 := by rw [hd']; linarith [hCl.d_lt, hCl.c₀_lt]
  have hsqrt : |√X.S.c₀| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hc1⟩
  have hW' : 1 ≤ X.W := hX₀.scaleW.symm ▸ hW
  have hKc' : 2 * C + 2 * X.W < X.Kc := by rw [hX₀.scaleW, hX₀.scaleK]; exact hKc
  intro s act A hA hp' hgood hout hm
  have hRegKer (B : ℝ) (hKB : K ≤ B) : RegionalKernelBudget X s.B B :=
    regional_budget X hCl.c_pos.le hCl.B_pos.le hO.grid.lawful hReg.coarse
      ((add_le_add_left (mul_le_mul_of_nonneg_left hside' hCl.B_pos.le) _).trans
        (hCol.trans hKB)) hO.bounded hO.covariant hex hO.step s.B
  have hroot := (root_budgets X hO.grid.lawful hReg.coarse hCl.c_pos.le hO.bounded hO.step).1
  have hcov := hw G X.prec X.T.dist X.range (hd G X.T) (range_budget hK hr₀ hscale)
    hP (X.free s.B s.m)
  have hAff (B : ℝ) (hKB : K ≤ B) : AffineBudget X s B :=
    affine_budget X s hCl.B_pos.le
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])) hCcov.le (hAffK.trans hKB)
      hroot hsqrt hO.grid hReg.coarse (block_count_bound hO.grid.lawful hside)
      hO.step.2.2.1 (hd G X.T) (by positivity) hcov
  exact step_jet hn hK hKe hKs hKp hEK hSK hKn hDK hD.le hvolK hCK
    (hX₀.scaleK.symm ▸ hKcK) hKc' hW' hC (hside'.trans hLK) (hR'.symm ▸ hRK)
    hR hc0 hc1 hds hds1 hO.grid hC' hReg.coarse (hd G X.T) (hd Lattice Periods.plane)
    hP hP' hscale hlog (he s A hp') (hs s) hA hp' hgood hout hm hRegKer hAff
    (fun x B f a b hB hab hwidth hf => hcut x B f a b hB hab hwidth hf)
    (fun B x f hB hf hx => hrec B x f hB hf hx) hCexp hCexpK
    (fun f x hf => hExp f x hf)

theorem MarkedJet.proof_of (hE : EnergyLowerAt.Stmt) (hSq : SquareError.Stmt)
    (hS : LargeStep.Stmt) : MarkedJet.Stmt := by
  classical
  intro n Cl hn hCl
  obtain ⟨D, hD, hd⟩ := TorusSiteDist.proof
  obtain ⟨me, Le, Pe, he⟩ := hE n Cl hn hCl
  obtain ⟨ms, Ls, Ps, hs⟩ := hSq n Cl hn hCl
  obtain ⟨mp, Lp, Pp, hp⟩ := PrecisionAt.proof n Cl hn hCl
  obtain ⟨Pg, hg⟩ := hS n (ms + 4) Cl hn
  obtain ⟨Ccut, hCcut, hCut⟩ := cutoff_power
  obtain ⟨Crec, hCrec, hRec⟩ := safe_reciprocal_power
  obtain ⟨Cexp, hCexp, hExp⟩ := JetNormExp.proof 8
  refine ⟨ms, max (max Le Ls) (max Lp 2), max (max Pe Ps) (max Pp Pg), ?_⟩
  intro L hL σ a
  simp only [max_le_iff] at hL
  obtain ⟨We, hWe, he⟩ := he L hL.1.1 σ a
  obtain ⟨Ws, hWs, hs⟩ := hs L hL.1.2 σ a
  obtain ⟨Wp, hWp, hp⟩ := hp L hL.2.1 σ a
  refine ⟨max (max We Ws) Wp, hWe.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro W hW
  simp only [max_le_iff] at hW
  obtain ⟨Ke₀, hKe₀, he⟩ := he W hW.1.1
  obtain ⟨Ks₀, hKs₀, hs⟩ := hs W hW.1.2
  obtain ⟨Kp₀, hKp₀, hp⟩ := hp W hW.2
  let C : ℝ := max (Cl.A 0) 0 * (5 * (L : ℝ))
  have hC : 0 ≤ C := mul_nonneg (le_max_right _ _) (by positivity)
  have hW' : 1 ≤ W := hWe.trans hW.1.1
  refine ⟨max (max Ke₀ Ks₀) (max Kp₀ (1 + 2 * C + 2 * W)),
    hKe₀.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro Kc hKc
  simp only [max_le_iff] at hKc
  obtain ⟨Ke, hKe, he⟩ := he Kc hKc.1.1
  obtain ⟨Ks, hKs, hs⟩ := hs Kc hKc.1.2
  obtain ⟨Kp, hKp, hp⟩ := hp Kc hKc.2.1
  obtain ⟨acov, Ccov, r₀, hacov, hCcov, hw⟩ := exists_windowBudget hKp hD
  let S : Finset ℝ :=
    {Ke, Ks, (n : ℝ) * Kp, D * 24 ^ 2, volumeConst n, C, Kc, 5 * (L : ℝ), Cl.R,
      Cl.B * (5 * (L : ℝ)) + Cl.B, 4 + 4 * Cl.B + (20 * (L : ℝ) + 1) ^ 2 + Ccov,
      r₀, Ccut, Crec, Cexp}
  obtain ⟨K, hK, hu⟩ := upper_constants S
  have hEK : Ke ≤ K := hu _ (by simp [S])
  have hSK : Ks ≤ K := hu _ (by simp [S])
  have hKn : (n : ℝ) * Kp ≤ K := hu _ (by simp [S])
  have hDK : D * 24 ^ 2 ≤ K := hu _ (by simp [S])
  have hvolK : volumeConst n ≤ K := hu _ (by simp [S])
  have hCK : C ≤ K := hu _ (by simp [S])
  have hKcK : Kc ≤ K := hu _ (by simp [S])
  have hLK : 5 * (L : ℝ) ≤ K := hu _ (by simp [S])
  have hRK : Cl.R ≤ K := hu _ (by simp [S])
  have hCol : Cl.B * (5 * (L : ℝ)) + Cl.B ≤ K := hu _ (by simp [S])
  have hAffK : 4 + 4 * Cl.B + (20 * (L : ℝ) + 1) ^ 2 + Ccov ≤ K := hu _ (by simp [S])
  have hr₀ : r₀ ≤ K := hu _ (by simp [S])
  have hCcutK : Ccut ≤ K := hu _ (by simp [S])
  have hCrecK : Crec ≤ K := hu _ (by simp [S])
  have hCexpK : Cexp ≤ K := hu _ (by simp [S])
  refine ⟨32 * K, by linarith, ?_⟩
  intro P hP
  simp only [max_le_iff] at hP
  obtain ⟨He, he⟩ := he P hP.1.1
  obtain ⟨Hs, hs⟩ := hs P hP.1.2
  obtain ⟨Hp, hp⟩ := hp P hP.2.1
  obtain ⟨Hg, hg⟩ := hg P hP.2.2 L hL.2.2 (1000 * K ^ 4)
    (by nlinarith [one_le_pow₀ (show 1 ≤ K by linarith) (n := 4)])
  refine ⟨max (max He Hs) (max Hp Hg), ?_⟩
  intro H hH k hk X₀ hX₀
  simp only [max_le_iff] at hH
  have he := he H hH.1.1 k hk X₀ hX₀
  have hs := hs H hH.1.2 k hk X₀ hX₀
  have hp := hp H hH.2.1 k hk X₀ hX₀
  have hscale := hg H hH.2.2 σ a W Kc k hk X₀ hX₀
  have hside : (X₀.g.side : ℝ) ≤ 5 * L := by
    rcases hX₀.side with h | h <;> rw [h] <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) L]
  have hC' : Cl.A 0 * (X₀.g.side : ℝ) ≤ C := by
    dsimp [C]
    exact mul_le_mul (le_max_left _ _) hside (Nat.cast_nonneg _) (le_max_right _ _)
  exact data_jet (me := me) (ms := ms) hn hCl hX₀ hK hKe hKs hKp hEK hSK hKn hDK hD
    hvolK hCK hC hKcK (by linarith [hKc.2.2]) hW' hLK hRK hCol hAffK
    hacov hCcov hr₀ hw hC' hd hp he hs hscale
    (fun x B f a b hB hab hwidth hf =>
      hCut x B 4 2 f a b (hCcutK.trans hB) hab hwidth hf)
    (fun B x f hB hf hx => hRec B x f (hCrecK.trans hB) hf hx)
    hCexp hCexpK (fun f x hf => hExp f x hf)

end SigmaModel
