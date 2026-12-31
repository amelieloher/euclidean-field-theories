module

public import SigmaModel.Proofs.Exp.MarkedValue.StepBound
public import SigmaModel.Proofs.Exp.Precision.Precision

/-!
# MarkedValue (l.exp.weights/compulsory, L1566–L1577)

Combine the unselected energy lower bound with the selected-square estimate and
the window normalization bound, using the large-step scales.
-/

public section

namespace SigmaModel

open Classical
open MarkedValue

private theorem plane_coarse (g : StepGrid) : Periods.plane.IsCoarse g Periods.plane := by
  intro x
  constructor
  · intro hx
    change x = 0 at hx
    exact ⟨0, rfl, by simp [hx]⟩
  · rintro ⟨Y, hY, rfl⟩
    change Y = 0 at hY
    simp [hY, Periods.plane]

private theorem weaken_regular {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {r : ℕ} {K K' δ κ : ℝ}
    (h : X.IsRegular r K δ κ true) (hle : K' ≤ K) : X.IsRegular r K' δ κ true := by
  refine { h with long := ?_ }
  intro z hz hp
  exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans (h.long z hz hp)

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

private abbrev markedQ (n : ℕ) : ℕ → ℝ → StepData → Prop :=
  Stepwise true n (fun {_} _ {G G'} _ _ _ K _ _ _ X =>
    ∀ (s : StepState n G G') (act : Finset (EdgeOf G)) (A : G' → Option Lattice),
      (∀ Y k, A Y = some k → k ∈ X.g.block) → X.IsPlaced s →
      X.IsGoodAtMarks s →
      (hasOutput s.m → ∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k))) →
      |X.marked s act A| ≤ Real.exp (-X.p ^ 2 / K * s.m.card))

private abbrev afterCut (n L : ℕ) (Cl : StepClass) (σ : ℕ → ℕ → ℝ)
    (a W Kc P₀ : ℝ) (Q : StepData → Prop) : Prop :=
  ∀ P : ℝ, P₀ ≤ P → ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, 1 ≤ k →
    ∀ X : StepData, X.IsRegular Cl n L σ a W Kc P H k → Q X

private theorem data_bound {n L k me ms : ℕ} {Cl : StepClass} {σ : ℕ → ℕ → ℝ}
    {a W Kc P H : ℝ} {X₀ : StepData}
    {K Ke Ks Kp D C : ℝ}
    (hn : 3 ≤ n) (hX₀ : X₀.IsRegular Cl n L σ a W Kc P H k)
    (hK : 1 ≤ K) (hKe : 1 ≤ Ke) (hKs : 1 ≤ Ks) (hKp : 1 ≤ Kp)
    (hEK : Ke ≤ K) (hSK : Ks ≤ K) (hKn : (n : ℝ) * Kp ≤ K)
    (hDK : D * 24 ^ 2 ≤ K) (hD : 0 < D)
    (hvolK : volumeConst n ≤ K) (hCK : C ≤ K) (hC : 0 ≤ C)
    (hKcK : Kc ≤ K) (hKc : 2 * C + 2 * W < Kc) (hW : 0 < W)
    (hLK : (5 : ℝ) * L ≤ K) (hRK : Cl.R ≤ K) (hR : 0 < Cl.R) (hc₀ : 0 ≤ Cl.c₀)
    (hC' : Cl.A 0 * (X₀.g.side : ℝ) ≤ C)
    (hd : ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (T : Periods G), IsSiteDist T.dist D)
    (hp : precisionQ 0 Kp X₀)
    (he : energyQ n me Ke X₀) (hs : squareQ n ms Ks X₀)
    (hscale : X₀.IsLarge (ms + 4) (1000 * K ^ 4)) :
    markedQ n ms (16 * K) X₀ := by
  classical
  intro 𝕜 _ G G' _ _ X r δ κ hData hReg
  subst X₀
  have he := he 𝕜 G G' X r δ κ rfl (weaken_regular hReg (by linarith))
  have hs := hs 𝕜 G G' X r δ κ rfl (weaken_regular hReg (by linarith))
  have hP := hp G G' X.T X.T' hReg.coarse
  have hP' := hp Lattice Lattice Periods.plane Periods.plane (plane_coarse X.g)
  have hlog := strength_log hX₀ hscale.normal.strength
  have hside : (X.g.side : ℝ) ≤ 5 * L := by
    rcases hX₀.side with h | h <;> rw [h] <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) L]
  obtain ⟨ε, ker, cov, hS, hO, _⟩ := hX₀.kernels
  have hR' : X.S.rStar = Cl.R := by rw [hS]; rfl
  have hc₀' : X.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  have hW' : 0 < X.W := hX₀.scaleW.symm ▸ hW
  have hKc' : 2 * C + 2 * X.W < X.Kc := by
    rw [hX₀.scaleW, hX₀.scaleK]
    exact hKc
  intro s act A hA hplaced hgood hout
  exact step_bound hn hK hKe hKs hKp hEK hSK hKn hDK hD.le hvolK hCK hC
    (hX₀.scaleK.symm ▸ hKcK) hKc' hW' (hside.trans hLK) (hR'.symm ▸ hRK) (hR'.symm ▸ hR)
    (hc₀'.symm ▸ hc₀) hO.grid hC' hReg.coarse (hd G X.T) (hd Lattice Periods.plane)
    hP hP' hscale hlog (he s A hplaced) (hs s) hA hplaced hgood hout

private theorem choose_constants (Ke Ks a b c d e f g : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ Ke ≤ K ∧ Ks ≤ K ∧ a ≤ K ∧ b ≤ K ∧ c ≤ K ∧
      d ≤ K ∧ e ≤ K ∧ f ≤ K ∧ g ≤ K := by
  let K := max 1 (max Ke (max Ks (max a (max b (max c (max d (max e (max f g))))))))
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_max_left _ _
  · apply le_max_of_le_right
    exact le_max_left _ _
  · apply le_max_of_le_right
    apply le_max_of_le_right
    exact le_max_left _ _
  · apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    exact le_max_left _ _
  · apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    exact le_max_left _ _
  · apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    exact le_max_left _ _
  · apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    exact le_max_left _ _
  · apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    exact le_max_left _ _
  · apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    exact le_max_left _ _
  · apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_right
    exact le_max_right _ _

private theorem finish_constants {n L me ms mp : ℕ} {Cl : StepClass} {σ : ℕ → ℕ → ℝ}
    {a W Kc Pe Ps Pp Pg Ke Ks Kp D C : ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L)
    (hKe : 1 ≤ Ke) (hKs : 1 ≤ Ks) (hKp : 1 ≤ Kp)
    (hD : 0 < D) (hd : ∀ (G : Type) [AddCommGroup G] [DecidableEq G]
      (T : Periods G), IsSiteDist T.dist D)
    (hC : 0 ≤ C) (hCdef : C = max (Cl.A 0) 0 * (5 * (L : ℝ)))
    (hW : 0 < W) (hKc : 2 * C + 2 * W < Kc) (hR : 0 < Cl.R) (hc₀ : 0 ≤ Cl.c₀)
    (he : afterCut n L Cl σ a W Kc Pe (energyQ n me Ke))
    (hs : afterCut n L Cl σ a W Kc Ps (squareQ n ms Ks))
    (hp : afterCut n L Cl σ a W Kc Pp (precisionQ mp Kp))
    (hg : ∀ P : ℝ, Pg ≤ P → ∀ L : ℕ, 2 ≤ L → ∀ K : ℝ, 1 ≤ K →
      ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∀ (σ : ℕ → ℕ → ℝ) (a W Kc : ℝ)
        (k : ℕ), 1 ≤ k → ∀ X : StepData, X.IsRegular Cl n L σ a W Kc P H k →
          X.IsLarge (ms + 4) K) :
    ∃ K : ℝ, 1 ≤ K ∧ afterCut n L Cl σ a W Kc (max (max Pe Ps) (max Pp Pg))
      (markedQ n ms K) := by
  obtain ⟨K, hK, hEK, hSK, hKn, hDK, hvolK, hCK, hKcK, hLK, hRK⟩ :=
    choose_constants Ke Ks ((n : ℝ) * Kp) (D * 24 ^ 2) (volumeConst n)
      C Kc (5 * (L : ℝ)) Cl.R
  refine ⟨16 * K, by linarith, ?_⟩
  intro P hP
  simp only [max_le_iff] at hP
  obtain ⟨He, he⟩ := he P hP.1.1
  obtain ⟨Hs, hs⟩ := hs P hP.1.2
  obtain ⟨Hp, hp⟩ := hp P hP.2.1
  obtain ⟨Hg, hg⟩ := hg P hP.2.2 L hL (1000 * K ^ 4)
    (by nlinarith [one_le_pow₀ hK (n := 4)])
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
    rw [hCdef]
    exact mul_le_mul (le_max_left _ _) hside (Nat.cast_nonneg _) (le_max_right _ _)
  exact data_bound (me := me) (ms := ms) hn hX₀ hK hKe hKs hKp hEK hSK hKn hDK hD hvolK hCK hC
    hKcK hKc hW hLK hRK hR hc₀ hC' hd hp he hs hscale

theorem MarkedValue.proof_of (hE : EnergyLowerAt.Stmt) (hSq : SquareError.Stmt)
    (hS : LargeStep.Stmt) : MarkedValue.Stmt := by
  classical
  intro n Cl hn hCl
  obtain ⟨D, hD, hd⟩ := TorusSiteDist.proof
  obtain ⟨me, Le, Pe, he⟩ := hE n Cl hn hCl
  obtain ⟨ms, Ls, Ps, hs⟩ := hSq n Cl hn hCl
  obtain ⟨mp, Lp, Pp, hp⟩ := PrecisionAt.proof n Cl hn hCl
  obtain ⟨Pg, hg⟩ := hS n (ms + 4) Cl hn
  have hR : 0 < Cl.R := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos hCl.c_pos.le h
    have hh' : 0 < 2 * Real.sqrt 2 := by positivity
    linarith [hCl.radius]
  have hc₀ : 0 ≤ Cl.c₀ := by linarith [hCl.d_lt, hCl.d_pos]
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
  have hW' : 0 < W := by linarith [hW.1.1, hWe]
  refine ⟨max (max Ke₀ Ks₀) (max Kp₀ (1 + 2 * C + 2 * W)),
    hKe₀.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro Kc hKc
  simp only [max_le_iff] at hKc
  obtain ⟨Ke, hKe, he⟩ := he Kc hKc.1.1
  obtain ⟨Ks, hKs, hs⟩ := hs Kc hKc.1.2
  obtain ⟨Kp, hKp, hp⟩ := hp Kc hKc.2.1
  exact finish_constants (me := me) (ms := ms) (mp := mp) (Pe := Pe) (Ps := Ps)
    (Pp := Pp) (Pg := Pg) hn hL.2.2 hKe hKs hKp hD hd hC rfl hW'
    (by linarith [hKc.2.2]) hR hc₀ he hs hp hg

end SigmaModel

