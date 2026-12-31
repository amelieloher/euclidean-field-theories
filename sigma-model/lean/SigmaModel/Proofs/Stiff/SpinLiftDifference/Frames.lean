module

public import SigmaModel.Proofs.Stiff.SpinLiftDifference.InnerJets

/-!
# The conclusion of `FrameFieldDifference` as bounds for the jets of the inner map

`SpinLiftDifference` (P2:L2684–2688). The sizes at both fields and the change, for the prediction
and the frame vectors, at every order including zero.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SigmaModel.SpinLiftDifference

open SigmaModel.Compact SigmaModel.Stiff

variable {g : Grid} {d : ℕ}

theorem changedDist_nonneg {R n : ℕ} (V V' : Config (Site R R) n) (Y : Site R R) :
    0 ≤ changedDist V V' Y := Real.iInf_nonneg fun _ => Nat.cast_nonneg _

/-- The conclusion of `FrameFieldDifference.Stmt` for one pair of fields. -/
def FrameConclusion (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Stiff.Frame d g.X) (C rate : ℝ) : Prop :=
  ∀ x : g.X, let r := changedDist V₀ V₁ (g.index x)
    (0 < r → ‖D.pred V₁ x - D.pred V₀ x‖ ≤ C * D.tests.τ * Real.exp (-rate * r) ∧
      ∀ u : Amb d, ‖E₁ x u - E₀ x u‖ ≤ C * D.tests.τ * Real.exp (-rate * r) * ‖u‖) ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ 8 → ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
      let near := ∑ i, (siteDist (g.index x) (I i) : ℝ)
      (‖jet (fun V' => D.pred V' x) V₁ I v‖ ≤ C * Real.exp (-rate * near) ∧
        ‖jet (fun V' => D.pred V' x) V₁ I v - jet (fun V' => D.pred V' x) V₀ I v‖ ≤
          C * Real.exp (-rate * (r + near))) ∧
      ∀ u : Amb d, ‖u‖ ≤ 1 →
        ‖jet (fun V' => D.localFrame V₁ E₁ V' x u) V₁ I v‖ ≤ C * Real.exp (-rate * near) ∧
        ‖jet (fun V' => D.localFrame V₁ E₁ V' x u) V₁ I v -
          jet (fun V' => D.localFrame V₀ E₀ V' x u) V₀ I v‖ ≤
          C * Real.exp (-rate * (r + near))

private theorem base_value {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Stiff.Frame d g.X} (h : Base D V E) (x : g.X) (o : Option (Fin d)) :
    frameFun D V E x o (fun Y => (V Y : Amb (d+1))) =
      o.elim (D.pred V x) fun a => E x (EuclideanSpace.single a 1) := by
  have h1 : hat (predSum D x fun Y => (V Y : Amb (d+1))) = D.pred V x := by
    rw [predSum_base]
    rfl
  cases o with
  | none => exact h1
  | some a =>
    change transport (D.pred V x) (hat (predSum D x fun Y => (V Y : Amb (d+1)))) _ = _
    rw [h1]
    exact transport_self ((h.frame x).2.2 _)

private theorem norm_base_value {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Stiff.Frame d g.X} (h : Base D V E) (x : g.X) (o : Option (Fin d)) :
    ‖frameFun D V E x o (fun Y => (V Y : Amb (d+1)))‖ = 1 := by
  rw [base_value h]
  cases o with
  | none => exact h.norm_pred x
  | some a =>
    obtain ⟨e, he⟩ := (h.frame x).2.1
    change ‖E x (EuclideanSpace.single a 1)‖ = 1
    rw [he, e.norm_map, PiLp.norm_single, norm_one]

/-- The jet of `frameFun` is the jet in the statement of `FrameFieldDifference`. -/
private theorem frame_jet {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Stiff.Frame d g.X} (h : Base D V E) (x : g.X) (o : Option (Fin d)) {k : ℕ}
    (I : Fin k → g.Y) (v : Fin k → Amb (d+1)) :
    iteratedFDeriv ℝ k (frameFun D V E x o) (fun Y => (V Y : Amb (d+1)))
        (fun i => Pi.single (I i) (v i)) =
      o.elim (jet (fun V' => D.pred V' x) V I v)
        fun a => jet (fun V' => D.localFrame V E V' x (EuclideanSpace.single a 1)) V I v := by
  have hn := (isOpen_goodSet D V).mem_nhds h.mem
  cases o with
  | none =>
    have he : normalizedExtension (fun V' => D.pred V' x)
        =ᶠ[𝓝 fun Y => (V Y : Amb (d+1))] frameFun D V E x none := by
      filter_upwards [hn] with w hw
      exact frameFun_none_eq D hw
    change _ = iteratedFDeriv ℝ k (normalizedExtension fun V' => D.pred V' x) _ _
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  | some a =>
    have he : normalizedExtension
          (fun V' => D.localFrame V E V' x (EuclideanSpace.single a 1))
        =ᶠ[𝓝 fun Y => (V Y : Amb (d+1))] frameFun D V E x (some a) := by
      filter_upwards [hn] with w hw
      exact frameFun_some_eq D a hw
    change _ = iteratedFDeriv ℝ k
      (normalizedExtension fun V' => D.localFrame V E V' x (EuclideanSpace.single a 1)) _ _
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]

theorem frameBounds_of {D : ConditionalData g d} {V₀ V₁ : Config g.Y (d+1)}
    {E₀ E₁ : Stiff.Frame d g.X} (h₀ : Base D V₀ E₀) (h₁ : Base D V₁ E₁) {C ρ : ℝ} (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (hτ1 : D.tests.τ ≤ 1)
    (h : FrameConclusion D V₀ V₁ E₀ E₁ C ρ) : FrameBounds D V₀ E₀ V₁ E₁ (2*C+2) ρ := by
  have hC' : 0 ≤ 2*C+2 := by linarith
  have key : ∀ (x : g.X) (o : Option (Fin d)) (L : List (g.Y × Amb (d+1))),
      (∀ a ∈ L, ‖a.2‖ ≤ 1) → L.length ≤ 8 →
      let near := (L.map fun a => (siteDist (g.index x) a.1 : ℝ)).sum
      let J₀ := iteratedFDeriv ℝ L.length (frameFun D V₀ E₀ x o)
        (fun Y => (V₀ Y : Amb (d+1))) (fun i => Pi.single (L.get i).1 (L.get i).2)
      let J₁ := iteratedFDeriv ℝ L.length (frameFun D V₁ E₁ x o)
        (fun Y => (V₁ Y : Amb (d+1))) (fun i => Pi.single (L.get i).1 (L.get i).2)
      ‖J₁‖ ≤ (C+1) * Real.exp (-ρ * near) ∧
        ‖J₁ - J₀‖ ≤ (C+2) * Real.exp (-ρ * (changedDist V₀ V₁ (g.index x) + near)) ∧
        ‖J₀‖ ≤ (2*C+2) * Real.exp (-ρ * near) := by
    intro x o L hL hlen near J₀ J₁
    have hr := changedDist_nonneg V₀ V₁ (g.index x)
    have hsum : ∑ i : Fin L.length, (siteDist (g.index x) (L.get i).1 : ℝ) = near := by
      change _ = (L.map fun a => (siteDist (g.index x) a.1 : ℝ)).sum
      rw [← List.sum_ofFn]
      congr 1
      conv_rhs => rw [← List.ofFn_get L, List.map_ofFn]
      rfl
    by_cases h0 : L.length = 0
    · have hnil : L = [] := List.length_eq_zero_iff.mp h0
      have hnear : near = 0 := by
        change (L.map fun a => (siteDist (g.index x) a.1 : ℝ)).sum = 0
        rw [hnil]
        rfl
      have hval : ∀ (V : Config g.Y (d+1)) (E : Stiff.Frame d g.X),
          ‖iteratedFDeriv ℝ L.length (frameFun D V E x o) (fun Y => (V Y : Amb (d+1)))
              (fun i => Pi.single (L.get i).1 (L.get i).2)‖ =
            ‖frameFun D V E x o (fun Y => (V Y : Amb (d+1)))‖ := by
        intro V E
        have hz : ∀ (k : ℕ), k = 0 → ∀ (w : Fin k → g.Y → Amb (d+1)),
            iteratedFDeriv ℝ k (frameFun D V E x o) (fun Y => (V Y : Amb (d+1))) w =
              frameFun D V E x o (fun Y => (V Y : Amb (d+1))) := by
          intro k hk w
          subst hk
          rfl
        rw [hz _ h0]
      have hn₁ : ‖J₁‖ = 1 := (hval V₁ E₁).trans (norm_base_value h₁ x o)
      have hn₀ : ‖J₀‖ = 1 := (hval V₀ E₀).trans (norm_base_value h₀ x o)
      have hd : ‖J₁ - J₀‖ ≤ (C+2) * Real.exp (-ρ * (changedDist V₀ V₁ (g.index x) + 0)) := by
        rw [add_zero]
        rcases hr.lt_or_eq with hpos | hzero
        swap
        · rw [← hzero, mul_zero, Real.exp_zero, mul_one]
          exact (norm_sub_le _ _).trans (by rw [hn₀, hn₁]; linarith)
        have hz : ∀ (k : ℕ), k = 0 → ∀ (w : Fin k → g.Y → Amb (d+1)),
            iteratedFDeriv ℝ k (frameFun D V₁ E₁ x o) (fun Y => (V₁ Y : Amb (d+1))) w -
              iteratedFDeriv ℝ k (frameFun D V₀ E₀ x o) (fun Y => (V₀ Y : Amb (d+1))) w =
              frameFun D V₁ E₁ x o (fun Y => (V₁ Y : Amb (d+1))) -
                frameFun D V₀ E₀ x o (fun Y => (V₀ Y : Amb (d+1))) := by
          intro k hk w
          subst hk
          rfl
        change ‖iteratedFDeriv ℝ L.length _ _ _ - iteratedFDeriv ℝ L.length _ _ _‖ ≤ _
        rw [hz _ h0, base_value h₁, base_value h₀]
        have hx := (h x).1 hpos
        have hτC : C * D.tests.τ ≤ C + 2 :=
          (mul_le_of_le_one_right hC hτ1).trans (by linarith)
        cases o with
        | none =>
          exact hx.1.trans (mul_le_mul_of_nonneg_right hτC (Real.exp_nonneg _))
        | some a =>
          have h2 := hx.2 (EuclideanSpace.single a 1)
          rw [PiLp.norm_single, norm_one, mul_one] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right hτC (Real.exp_nonneg _))
      rw [hnear]
      refine ⟨?_, hd, ?_⟩
      · rw [hn₁, mul_zero, Real.exp_zero, mul_one]
        linarith
      · rw [hn₀, mul_zero, Real.exp_zero, mul_one]
        linarith
    · have hm := (h x).2 L.length (Nat.one_le_iff_ne_zero.mpr h0) hlen (fun i => (L.get i).1)
        (fun i => (L.get i).2) fun i => hL _ (List.get_mem L i)
      simp only [hsum] at hm
      have hb : ‖J₁‖ ≤ C * Real.exp (-ρ * near) ∧
          ‖J₁ - J₀‖ ≤ C * Real.exp (-ρ * (changedDist V₀ V₁ (g.index x) + near)) := by
        have e₁ := frame_jet h₁ x o (fun i => (L.get i).1) (fun i => (L.get i).2)
        have e₀ := frame_jet h₀ x o (fun i => (L.get i).1) (fun i => (L.get i).2)
        change J₁ = _ at e₁
        change J₀ = _ at e₀
        rw [e₁, e₀]
        cases o with
        | none => exact hm.1
        | some a =>
          exact hm.2 (EuclideanSpace.single a 1) (by rw [PiLp.norm_single, norm_one])
      have hexp : Real.exp (-ρ * (changedDist V₀ V₁ (g.index x) + near)) ≤
          Real.exp (-ρ * near) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_add_of_nonneg_left hr) (by linarith))
      refine ⟨hb.1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)),
        hb.2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)), ?_⟩
      have h3 := norm_le_norm_add_norm_sub J₁ J₀
      refine h3.trans ((add_le_add hb.1 (hb.2.trans (mul_le_mul_of_nonneg_left hexp hC))).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  refine ⟨hC', fun x o L hL hlen => (key x o L hL hlen).2.2,
    fun x o L hL hlen => (key x o L hL hlen).1.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)),
    fun x o L hL hlen => (key x o L hL hlen).2.1.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))⟩

end SigmaModel.SpinLiftDifference
