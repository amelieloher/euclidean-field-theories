module

public import YMFlow.M2.Proofs.OnEvent.Domain
public import YMFlow.M2.Proofs.OnEvent.EnergyS
public import YMFlow.M2.Proofs.OnEvent.EvInst
public import YMFlow.M2.Proofs.OnEvent.PjBound
public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.OneStep.XM2

/-!
# OnEvent: the norm of the derivatives of `Ψ` on the event (09:311-379)

The energy on the event, the derivatives of its Gaussian expansion, the polynomial part and the remainder are put
together: each of the four parts of `Ψ` on `ℤ⁴` is compared with its counterpart on the torus.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset YMFlow YMFlow.M2 YMFlow.Lib.Poly
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The four comparisons give the norm. -/
theorem norm_of_parts {X : Type} [MeasurableSpace X] {P : Measure X} {𝒰 : Set X} (h𝒰 : MeasurableSet 𝒰)
    (h0 : P 𝒰 ≠ 0) (hT : P 𝒰 ≠ ∞) {p : ℝ} (hp : 1 ≤ p) {Ψ g G : X → ℝ} {A₁ A₂ A₃ A₄ C β v ε₁ : ℝ} (hβ : 1 ≤ β)
    (hε : 0 ≤ ε₁) (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (h3 : 0 ≤ A₃) (h4 : 0 ≤ A₄) (hC : 0 ≤ C)
    (hg : AEMeasurable g (P.restrict 𝒰))
    (hG : AEMeasurable G (P.restrict 𝒰)) (hgn : normPU P 𝒰 p g ≤ ENNReal.ofReal (A₁ * β ^ (-v)))
    (hGn : normPU P 𝒰 p G ≤ ENNReal.ofReal (C * β ^ (-v + ε₁)))
    (h : ∀ V ∈ 𝒰, |Ψ V| ≤ (A₁ * β ^ (-v) + A₁ * |g V|) + G V + A₂ * β ^ (-v) + A₃ * β ^ (-v) +
      A₄ * β ^ (-v + ε₁)) :
    normPU P 𝒰 p Ψ ≤ ENNReal.ofReal ((A₁ + A₂ + A₃ + A₄ + A₁ * A₁ + C) * β ^ (-v + ε₁)) := by
  have hb : 0 ≤ β ^ (-v) := Real.rpow_nonneg (by linarith) _
  have hb' : 0 ≤ β ^ (-v + ε₁) := Real.rpow_nonneg (by linarith) _
  have hle : β ^ (-v) ≤ β ^ (-v + ε₁) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  refine (normPU_dom h𝒰 h0 hT hp (Finset.univ : Finset Bool) (Φ := fun i => if i then g else G)
    (k := fun i => if i then A₁ else 1) (b := fun i => if i then A₁ * β ^ (-v) else C * β ^ (-v + ε₁))
    (A := (A₁ + A₂ + A₃) * β ^ (-v) + A₄ * β ^ (-v + ε₁)) (by positivity) (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_)
    (Ψ := Ψ) fun V hV => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · cases i <;> simp [h1]
  · cases i <;> simp <;> positivity
  · cases i <;> simp [hg, hG]
  · cases i <;> simp [hgn, hGn]
  · refine (h V hV).trans ?_
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, one_mul]
    linarith [le_abs_self (G V)]
  · simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ A₁ + A₂ + A₃ + A₁ * A₁)]

theorem abs_five {t q s s' r e T I b₁ b₂ b₃ b₄ b₅ : ℝ} (h1 : |e - t| ≤ b₁) (h2 : |e - (T + I)| ≤ b₂)
    (h3 : |T - (q + s)| ≤ b₃) (h4 : |I - r| ≤ b₄) (h5 : |s' - s| ≤ b₅) : |t - q - s' - r| ≤ b₁ + b₂ + b₃ + b₄ + b₅ := by
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-- The a.s. form of the block average on the event, near the centre. -/
def QNear (K : Construction N ε) (c₁ : ℝ) (χ₀ : ℝ → ℝ) (D : ℝ) : Prop :=
  ∃ β₁ : ℝ, ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D), β₁ ≤ F.βs m →
    ∀ V ∈ S.𝒰, ∀ f : Link (Torus (F.side (m + 1))), LinkOfCubeT S.o S.RY f →
      (pdist f.1 S.o : ℝ) ≤ Real.log (F.βs m) ^ 4 →
      ∀ᵐ p ∂(F.condLaw m hm1 V), S.chi p.1 V ≠ 0 → gaugeAct (S.g V) (Qp F m hm1 p) f =
        K.qLocal (expField (S.s • S.Afld p.1 V)) f

/-- **The norm of the derivatives of `Ψ` on the event.** -/
theorem psi_norm (hPoly : Polynomials.Stmt N ε K) (hGT : GraphsTorus.Stmt N ε K) (hR : Remainder.Stmt N ε K)
    (hO : Omission.Difference N ε K) (hV : Vertices.PartTorus K) (hHG : HeatGauss.PartP K)
    (hGB : GraphsBound.PartBounds K) (hGA : GaussAverage.PartAvg N ε K) (hFl : Fluctuation.Stmt N ε K) (hSE : SmoothEnergy.Stmt N ε K)
    (hCL : CondLaw.Stmt N ε K) {c : ℝ} (Cj : ℕ → ℝ) (q : ℕ) {u : ℝ} (CW : ℝ) (CR : ℝ → ℝ → ℝ) (hc : 0 < c)
    (hu : 1 / 2 ≤ u) (H : HaarChart N) (n : ℕ) {c₁ : ℝ} (hc₁ : LogRadius N c₁) {χ₀ : ℝ → ℝ} (hχ : CutoffSpec χ₀) {D : ℝ}
    (hD6 : 6 ≤ D) {p : ℝ} (hp : 1 ≤ p) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hQ : QNear K c₁ χ₀ D) :
    ∃ C₀ C : ℝ, ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR → ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
    C₀ ≤ F.βs m → ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
    IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params)) →
    ∀ o : Pt ℤ, proj (F.side (m + 1)) o = S.o → ∀ j < 3, ∀ es : Fin (j + 1) → Link ℤ,
    (∀ i, es i ∈ cubeL o S.RY) → (∀ i, (pdist (es i).1 o : ℝ) ≤ Real.log (F.βs m) ^ 4) →
    ∀ as : Fin (j + 1) → LieIdx N, normPU (F.law (m + 1) hm1) S.𝒰 p (fun V =>
      PsiDerivZ F m hm1 (W F m hm1.prev) H n P Z (cubeLift o S.RY (S.Bfld V)) es (fun i => lieBasis N (as i))) ≤
        ENNReal.ofReal (C * F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + ε₁)) := by
  classical
  have hN : 0 < N := by have := K.two_le_N; omega
  set v := min (u + 1 / 2) (((n : ℝ) + 1) / 2) with hv
  obtain ⟨n₀, hn₀, hn₀u, hv₀⟩ : ∃ n₀ : ℕ, n₀ ≤ n ∧ (n₀ : ℝ) ≤ 2 * u + 1 ∧ v ≤ min (u + 1 / 2) (((n₀ : ℝ) + 1) / 2) := by
    refine ⟨min n ⌈2 * u⌉₊, min_le_left _ _, ?_, le_min (min_le_left _ _) ?_⟩
    · exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.ceil_lt_add_one (by linarith)).le
    · rcases min_choice n ⌈2 * u⌉₊ with h | h
      · rw [h]; exact min_le_right _ _
      · rw [h]; exact (min_le_left _ _).trans (by linarith [Nat.le_ceil (2 * u)])
  obtain ⟨β₁, hQ⟩ := hQ
  obtain ⟨l₁, A₁, hA₁, hEn⟩ := energy_main (χ₀ := χ₀) hR hO hSE hCL.1 hCL.2.1 hN hc₁ hD6 hp v
  obtain ⟨C₂, C, hC₂, hC, hEv⟩ := ev_step hPoly (YMFlow.Lib.Taylor.SB.derivNorm N) hV hN Cj q CW CR hc hu H n₀ hn₀u hc₁
    hχ hD6 hp hε₁
  obtain ⟨β₂, A₂, hA₂, hTf⟩ := tform_main (c₁ := c₁) (χ₀ := χ₀) (u := u) hFl hGT hHG H hc Cj q n₀ CW CR hD6 v
  obtain ⟨l₃, A₃, hA₃, hRm⟩ := rem_main (c₁ := c₁) (χ₀ := χ₀) (u := u) hR hFl hGA c Cj q CW CR hc hD6 v
  obtain ⟨A₄, hA₄, hPj⟩ := pj_main (c₁ := c₁) (χ₀ := χ₀) (u := u) hGB H hc Cj q n CW CR hD6 hε₁
  obtain ⟨c₀, C₀, hc₀, hC₀, hEF⟩ := hR.2.2.2.2.2.2.1 q c Cj
  obtain ⟨η, hη, hη1, hin⟩ := YMFlow.Lib.OneStep.inputs_unif (N := N) hc Cj q n CW
  refine ⟨max (max β₁ (Real.exp l₁)) (max C₂ (max β₂ (Real.exp l₃))), A₁ + A₂ + A₃ + n * A₄ + A₁ * A₁ + C, ?_⟩
  intro W hW F m hm1 S hβ Ω₀ _ P Z hZ o ho j hj es hes hd as
  have hβ3 := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hβ0 : 0 < F.βs m := by linarith
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4, hb5⟩ : (β₁ ≤ F.βs m ∧ Real.exp l₁ ≤ F.βs m) ∧ C₂ ≤ F.βs m ∧ β₂ ≤ F.βs m ∧
      Real.exp l₃ ≤ F.βs m := by simpa only [max_le_iff] using hβ
  have hcls := (hin (W F m hm1.prev) (hW.2.2.1 F m hm1.prev)).1
  have hM := YMFlow.Lib.Resolvent.stepMatT_posDef K hFl ⟨η, c / 2, hη, hη1, half_pos hc, hcls⟩ (F.side_succ hm1)
  obtain ⟨y, hy⟩ := exists_isY hV (W F m hm1.prev) H (F.side_succ hm1)
  obtain ⟨X, hX⟩ : ∃ X, X = Finset.univ.image fun i => projLink (F.side (m + 1)) (es i) := ⟨_, rfl⟩
  have hX1 : ∀ i, projLink (F.side (m + 1)) (es i) ∈ X := fun i => hX ▸ mem_image_of_mem _ (mem_univ i)
  have hX2 : ∀ f ∈ X, ∃ i, projLink (F.side (m + 1)) (es i) = f := fun f hf => by
    obtain ⟨i, -, hi⟩ := mem_image.1 (hX ▸ hf); exact ⟨i, hi⟩
  have hXc : ∀ f ∈ X, LinkOfCubeT S.o S.RY f := fun f hf => by
    obtain ⟨i, rfl⟩ := hX2 f hf; exact ho ▸ link_of_cubeL (hes i)
  have hXd : ∀ f ∈ X, (pdist f.1 S.o : ℝ) ≤ Real.log (F.βs m) ^ 4 := fun f hf => by
    obtain ⟨i, rfl⟩ := hX2 f hf
    have h := YMFlow.Lib.LatticeSym.pdist_proj_le (F.side (m + 1)) (es i).1 o
    rw [ho] at h
    exact (Nat.cast_le.2 h).trans (hd i)
  set L := wL (fun i => projLink (F.side (m + 1)) (es i)) as with hLd
  have hLne : L ≠ [] := by rw [hLd, wL, Ne, List.ofFn_eq_nil_iff]; omega
  have hL3 : L.length ≤ 3 := by rw [hLd, wL, List.length_ofFn]; omega
  have hLX : ∀ b ∈ L, b.1 ∈ X := fun b hb => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hb; exact hX1 i
  obtain ⟨⟨hg1, hg2⟩, hE⟩ := hEn F m hm1 S ((Real.le_log_iff_exp_le hβ0).2 hb2) o ho j hj es hes hd X hX1 hX2
  obtain ⟨G, hG1, hG2, hG3⟩ := hEv W hW F m hm1 S hb3 (· ∈ X) L hLne hL3
    (fun b hb => ⟨hLX b hb, (hXc _ (hLX b hb)).1, hXd _ (hLX b hb)⟩)
    (fun V hVU => by
      have h := (Finset.eventually_all X).2 fun f hf => hQ F m hm1 S hb1 V hVU f (hXc f hf) (hXd f hf)
      filter_upwards [h] with p hp h0 f hf using hp f hf h0)
    hM y hy (fun V _ => rem_BD hR F hm1.prev _ (hEF F m hm1.prev _) (by positivity) _)
  obtain ⟨hU0, hUT⟩ := event_ne_zero S
  refine norm_of_parts S.𝒰_meas hU0 hUT hp (by linarith) hε₁.le hA₁ hA₂ hA₃ (by positivity) hC hg1 hG1 hg2
    (hG3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith)) hC))) fun V hVU => ?_
  have h1 := hE V hVU as
  have h2 := hG2 V hVU
  have h3 := hTf W hW F m hm1 S hb4 hM y hy o ho j hj es hes V as
  have h4 := hRm W hW F m hm1 S ((Real.le_log_iff_exp_le hβ0).2 hb5) Ω₀ P Z hZ o ho j hj es hd hM V as
  rw [itD_energy_S hCL.1 hCL.2.2.1 hN.ne' hc₁ S (· ∈ X) hXc hVU _ hLne hL3] at h1
  exact abs_five h1 h2 h3 h4 (tail_le (by linarith) hA₄ (hv₀.trans (min_le_right _ _)) _
    (hPj W hW F m hm1 S o ho _ es hes V as) hn₀)

end YMFlow.M2.Proofs.OnEvent
