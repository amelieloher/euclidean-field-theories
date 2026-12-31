module

public import YMFlow.M3.Proofs.Retained.JetV
public import YMFlow.M3.Proofs.Retained.ActF
public import YMFlow.M3.Proofs.Retained.YzL
public import YMFlow.Lib.Ward.RV9

/-!
# x.retained, stage E13: the left side along a diagonal sequence of tori

If the derivatives at the flat field of `F_m` and of the torus sums of `W₁ + a₁W₀` have the same limits, then there are tori `φ(R)` and coarse
fields `A_R`, cutoffs of `A^{(1)}`, along which the derivatives of `B ↦ F(exp(B)exp(sA_R))` converge to the vertices of `W₁ + a₁W₀` at `U^{(t)}`
(`lhs_lim`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open VX

variable {N : ℕ}

/-- The derivative of `f = (f - (g + ah)) + (g + ah)`. -/
theorem it_comb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : E → ℝ} {d : ℕ} (hf : ContDiffAt ℝ d f 0) (hg : ContDiffAt ℝ d g 0)
    (hh : ContDiffAt ℝ d h 0) (a : ℝ) (v : Fin d → E) : iteratedFDeriv ℝ d (fun x => f x - (g x + a * h x)) 0 v +
      (iteratedFDeriv ℝ d g 0 v + a * iteratedFDeriv ℝ d h 0 v) = iteratedFDeriv ℝ d f 0 v := by
  have hh' : ContDiffAt ℝ d (fun x => a • h x) 0 := show ContDiffAt ℝ d (fun x => a * h x) 0 from contDiffAt_const.mul hh
  have e1 : iteratedFDeriv ℝ d (fun x => g x + a • h x) 0 = iteratedFDeriv ℝ d g 0 + a • iteratedFDeriv ℝ d h 0 := by
    rw [fun_iteratedFDeriv_add_apply hg hh', iteratedFDeriv_const_smul_apply' hh]
  have e2 : iteratedFDeriv ℝ d (fun x => f x - (g x + a • h x)) 0 = iteratedFDeriv ℝ d f 0 - (iteratedFDeriv ℝ d g 0 + a • iteratedFDeriv ℝ d h 0) := by
    rw [fun_iteratedFDeriv_sub_apply hf (hg.add hh'), e1]
  have e3 := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin d => E) ℝ => T v) e2
  refine (congrArg (· + (iteratedFDeriv ℝ d g 0 v + a * iteratedFDeriv ℝ d h 0 v)) e3).trans ?_
  show iteratedFDeriv ℝ d f 0 v - (iteratedFDeriv ℝ d g 0 v + a * iteratedFDeriv ℝ d h 0 v) + _ = _
  ring

/-- The choice of a diagonal sequence. -/
theorem diag {P : ℕ → ℕ → Prop} (h : ∀ R, ∀ᶠ m in atTop, P R m) : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ R, P R (φ R) := by
  have h1 : ∀ R, ∃ m, R ≤ m ∧ P R m := fun R => ((eventually_ge_atTop R).and (h R)).exists
  choose φ h2 h3 using h1
  exact ⟨φ, tendsto_atTop_mono h2 tendsto_id, h3⟩

/-- Finite sets of links which exhaust the lattice. -/
theorem exh (S₀ : Finset (Link ℤ)) : ∃ S : ℕ → Finset (Link ℤ), (∀ R, S₀ ⊆ S R) ∧ ∀ e, ∀ᶠ R in atTop, e ∈ S R := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Link ℤ)
  refine ⟨fun R => S₀ ∪ (Finset.range R).image f, fun R => Finset.subset_union_left, fun e => ?_⟩
  obtain ⟨n, rfl⟩ := hf e
  filter_upwards [eventually_gt_atTop n] with R hR
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_range.2 hR))

/-- The cutoffs of `A^{(1)}` on tori which are large enough are a coarse line. -/
theorem cut_line {X : Lie N} (hX : ‖X‖ = 1) {L : ℕ → ℕ+} (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) {S : ℕ → Finset (Link ℤ)}
    (hS : ∀ e, ∀ᶠ R in atTop, e ∈ S R) (hi : ∀ R, ∀ e : S R, YMFlow.Lib.Torus.lft (proj (L R) e.1.1) = e.1.1) {θ : ℝ} (hθ : 0 < θ) :
    CLine hL θ (fun R => pS (S R) (L R) (Lib.Misc.rT (S R) (magA1 X))) fun ℓ => crd (magA1 X) ℓ := by
  have hj : ∀ R, Function.Injective fun e : S R => projLink (L R) e.1 := fun R e e' he => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext (by rw [← hi R e, ← hi R e', h1]) h2)
  refine ⟨⟨θ⁻¹, (inv_pos.2 hθ).le, Eventually.of_forall fun R ℓ => ?_⟩, fun ℓ => ?_⟩
  · have hn := (fSys N hL).nT_nonneg R ℓ
    by_cases h : ∃ e : S R, projLink (L R) e.1 = ℓ.1
    · obtain ⟨e, he⟩ := h
      have e1 : crd (pS (S R) (L R) (Lib.Misc.rT (S R) (magA1 X))) ℓ = inner ℝ (lieBasis N ℓ.2) (magA1 X e.1) := by
        unfold crd; rw [← he, pS_on (hj R)]; rfl
      have e2 : (pdist e.1.1 0 : ℝ) = (fSys N hL).nT R ℓ := by
        rw [← (fSys N hL).nT_lf R ℓ]
        show _ = ((pdist (YMFlow.Lib.Torus.lft ℓ.1.1) 0 : ℕ) : ℝ)
        rw [← he]
        exact congrArg (fun x => ((pdist x 0 : ℕ) : ℝ)) (hi R e).symm
      rw [e1]
      have b1 := abs_real_inner_le_norm (lieBasis N ℓ.2) (magA1 X e.1)
      rw [(lieBasis N).orthonormal.1, one_mul] at b1
      refine (b1.trans (norm_magA1_le X hX.le e.1)).trans ?_
      rw [e2]
      have b2 := Real.add_one_le_exp (θ * (fSys N hL).nT R ℓ)
      calc (fSys N hL).nT R ℓ = θ⁻¹ * (θ * (fSys N hL).nT R ℓ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hθ).le
    · have e1 : crd (pS (S R) (L R) (Lib.Misc.rT (S R) (magA1 X))) ℓ = 0 := by
        unfold crd; rw [pS_off _ fun e he => h ⟨e, he⟩, inner_zero_right]
      rw [e1, abs_zero]; positivity
  · refine tendsto_const_nhds.congr' ((hS ℓ.1).mono fun R hR => ?_)
    show _ = inner ℝ (lieBasis N ℓ.2) (pS (S R) (L R) (Lib.Misc.rT (S R) (magA1 X)) (projLink (L R) (⟨ℓ.1, hR⟩ : S R).1))
    rw [pS_on (hj R)]
    rfl

/-- A unit field. -/
theorem unit_pS {L : ℕ+} {S : Finset (Link ℤ)} (hj : Function.Injective fun e : S => projLink L e.1) {e : Link ℤ} (he : e ∈ S) (Y : Lie N) :
    pS S L (Pi.single ⟨e, he⟩ Y) = atLink (projLink L e) Y := by
  funext f
  by_cases h : ∃ e' : S, projLink L e'.1 = f
  · obtain ⟨e', rfl⟩ := h
    rw [pS_on hj]
    unfold atLink
    by_cases h1 : e' = ⟨e, he⟩
    · rw [h1, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne fun h2 => h1 (hj h2)]
  · rw [pS_off _ fun e' he' => h ⟨e', he'⟩]
    exact (Pi.single_eq_of_ne (M := fun _ => Lie N) (fun h2 => h ⟨⟨e, he⟩, h2.symm⟩) _).symm

variable {c c' : ℝ} {Cj Cj' : ℕ → ℝ}

/-- The vertices of a torus sum along a convergent line. -/
theorem act_cl (W : LocalTerms N c Cj) {L : ℕ → ℕ+} {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop}
    {A : ∀ m, Field (Torus (L m)) (Lie N)} {u : FLab N → ℝ} (hA : ∀ θ, 0 < θ → CLine hL θ A u) {d : ℕ} (is : Fin (d + 1) → FLab N) {n : ℕ}
    (hn : n ≤ 2) : Tendsto (fun m => taylorCoeff n fun s : ℝ => dirDeriv (fun B => W.onTorus (expMul B (expField (s • A m)))) 0
      (fun r => projLink (L m) (is r).1) fun r => lieBasis N (is r).2) atTop
        (𝓝 (∑' q : Pt ℤ × Finset (Link ℤ), wZ W (fun _ => True) (lnJ u) n is q.1 q.2)) := by
  have hc := W.c_pos
  have hd : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  set κ : ℝ := c / (4 * (d + 1 : ℕ))
  have hκ : 0 < κ := by positivity
  have hκd : κ * (d + 1 : ℕ) = c / 4 := by simp only [κ]; field_simp
  set μ := min (κ / 8) (c / 4)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  have m1 : μ ≤ κ / 8 := min_le_left _ _
  have m2 : μ ≤ c / 4 := min_le_right _ _
  have hA' := hA (μ / 2) (half_pos hμ)
  have p : FPath hL (μ / 2) 1 (fun m (s : ℝ) => s • A m) (lnJ u) :=
    ⟨Eventually.of_forall fun m => line_smooth _, Eventually.of_forall fun m => zero_smul ℝ _, hA'.UDec, hA'.UCvg⟩
  exact (act_good W (Nat.succ_pos d) p (half_pos hμ).le zero_le_one (by linarith) (by linarith : 4 * μ < κ) (by rw [hκd]; linarith)).lim n hn is

/-- The vertices of a torus sum along a coarse line. -/
theorem act_line (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) {L : ℕ → ℕ+} {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop}
    {A : ∀ m, Field (Torus (L m)) (Lie N)} (hA : ∀ θ, 0 < θ → CLine hL θ A fun ℓ => crd (magA1 X) ℓ) {d : ℕ} (is : Fin (d + 1) → FLab N) :
    Tendsto (fun m => tT fun s : ℝ => dirDeriv (fun B => W.onTorus (expMul B (expField (s • A m)))) 0 (fun r => projLink (L m) (is r).1)
      fun r => lieBasis N (is r).2) atTop (𝓝 (tT fun t => actionDerivZ W (magField X t) (lk is) (bs is))) := by
  have g' := tends_mk fun n hn => act_cl W hA is hn
  refine (g'.congr fun m => rfl).trans (le_of_eq (congrArg 𝓝 (congrArg T3.mk (funext fun n => ?_))))
  exact act_F1 W X hX is (Nat.lt_succ_iff.1 n.2)

theorem n3_cont : Continuous fun a : T3 => n3 a := by
  have q : ∀ k : Fin 3, Continuous fun a : T3 => a k := fun k => continuous_apply (A := fun _ => ℝ) k
  exact ((q 0).abs.add (q 1).abs).add (q 2).abs

/-- A sequence in `T3` with `n3 < 1/(R+1)` tends to zero. -/
theorem n3_squeeze {f : ℕ → T3} (h : ∀ R : ℕ, n3 (f R) < 1 / ((R : ℝ) + 1)) : Tendsto f atTop (𝓝 0) := by
  refine (tendsto_pi_nhds (f := fun R => (f R : T3)) (g := (0 : T3))).2 fun k => ?_
  refine squeeze_zero_norm (fun R => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_trans ?_ (h R).le
  have q0 := abs_nonneg (f R 0); have q1 := abs_nonneg (f R 1); have q2 := abs_nonneg (f R 2)
  rw [Real.norm_eq_abs]
  unfold n3
  fin_cases k
  · show |f R 0| ≤ _; linarith
  · show |f R 1| ≤ _; linarith
  · show |f R 2| ≤ _; linarith

/-- **The left side along a diagonal sequence of tori.** -/
theorem lhs_lim (W1 : LocalTerms N c Cj) (W0 : LocalTerms N c' Cj') (a₁ : ℝ) {X : Lie N} (hX : ‖X‖ = 1) {ρ : ℝ} (O : LgOk N ρ) {L : ℕ → ℕ+}
    (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) {F : ∀ m, Field (Torus (L m)) (SU N) → ℝ} (hF : ∀ m, IsSmoothT (F m)) {d : ℕ}
    (hd7 : d + 1 + 2 ≤ 7) (hj : ∀ k, 1 ≤ k → k ≤ d + 1 + 2 → ∀ is : Fin k → FLab N, Tendsto (fun m =>
      dirDeriv (fun B => F m (expField B) - (W1.onTorus (expField B) + a₁ * W0.onTorus (expField B))) 0 (fun r => projLink (L m) (is r).1)
        fun r => lieBasis N (is r).2) atTop (𝓝 0)) (is : Fin (d + 1) → FLab N) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ A : ∀ R, Field (Torus (L (φ R))) (Lie N),
      (∀ (hL' : Tendsto (fun R => (L (φ R) : ℕ)) atTop atTop) (θ : ℝ), 0 < θ → CLine hL' θ A fun ℓ => crd (magA1 X) ℓ) ∧
      Tendsto (fun R => tT fun s : ℝ => iteratedFDeriv ℝ (d + 1) (fun B => F (φ R) (expMul B (expField (s • A R)))) 0
        fun r => bT (L ∘ φ) (is r) R) atTop (𝓝 ((tT fun t => actionDerivZ W1 (magField X t) (lk is) (bs is)) +
          a₁ • tT fun t => actionDerivZ W0 (magField X t) (lk is) (bs is))) := by
  obtain ⟨S, hS0, hS⟩ := exh (Finset.univ.image fun r => (is r).1)
  have hm : ∀ R r, (is r).1 ∈ S R := fun R r => hS0 R (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  set V : ∀ m, Field (Torus (L m)) (SU N) → ℝ := fun m U => W1.onTorus U + a₁ * W0.onTorus U
  have hsW : ∀ {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (m : ℕ) (U : Field (Torus (L m)) (SU N)),
      ContDiffAt ℝ (d + 1 + 2 : ℕ) (fun B => W.onTorus (expMul B U)) 0 := fun W m U =>
    smT_chart (F := fun U => W.onTorus U) (YMFlow.Lib.Torus.isCk_torusSum W) U _
  have hsV : ∀ m U, ContDiffAt ℝ (d + 1 + 2 : ℕ) (fun B => V m (expMul B U)) 0 := fun m U => (hsW W1 m U).add (contDiffAt_const.mul (hsW W0 m U))
  have hsF : ∀ m U, ContDiffAt ℝ (d + 1 + 2 : ℕ) (fun B => F m (expMul B U)) 0 := fun m U => smT_chart (hF m) U _
  set α : ∀ R, S R → Lie N := fun R => Lib.Misc.rT (S R) (magA1 X)
  set b : ∀ R, Fin (d + 1) → S R → Lie N := fun R r => Pi.single ⟨(is r).1, hm R r⟩ (lieBasis N (is r).2)
  set Δ : ℕ → ℕ → T3 := fun R m => tT fun s : ℝ => iteratedFDeriv ℝ (d + 1)
    (fun B => (fun U => F m U - V m U) (expMul B (expField (s • pS (S R) (L m) (α R))))) 0 fun r => pS (S R) (L m) (b R r)
  have h1 : ∀ R, Tendsto (Δ R) atTop (𝓝 0) := fun R =>
    lhs_zero (F := fun m U => F m U - V m U) (n₀ := d + 1 + 2) (fun m U => (hsF m U).sub (hsV m U)) hj O (S R) (proj_inj_ev hL (S R)) (α R)
      (Nat.succ_pos d) le_rfl hd7 (b R)
  have h2 : ∀ R : ℕ, ∀ᶠ m in atTop, n3 (Δ R m) < 1 / ((R : ℝ) + 1) ∧ ∀ e : S R, YMFlow.Lib.Torus.lft (proj (L m) e.1.1) = e.1.1 := fun R =>
    (((n3_cont.tendsto _).comp (h1 R)).eventually (gt_mem_nhds (by rw [n3_zero]; positivity))).and (eventually_all.2 fun e => lft_proj_ev hL e.1.1)
  obtain ⟨φ, hφ, h3⟩ := diag h2
  have hLφ : Tendsto (fun R => (L (φ R) : ℕ)) atTop atTop := hL.comp hφ
  have hinj : ∀ R, Function.Injective fun e : S R => projLink (L (φ R)) e.1 := fun R e e' he => by
    obtain ⟨q1, q2⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext (by rw [← (h3 R).2 e, ← (h3 R).2 e', q1]) q2)
  have hA : ∀ (hL' : Tendsto (fun R => (L (φ R) : ℕ)) atTop atTop) (θ : ℝ), 0 < θ →
      CLine hL' θ (fun R => pS (S R) (L (φ R)) (α R)) fun ℓ => crd (magA1 X) ℓ := fun hL' θ hθ => cut_line hX hL' hS (fun R => (h3 R).2) hθ
  refine ⟨φ, hφ, fun R => pS (S R) (L (φ R)) (α R), hA, ?_⟩
  have hb : ∀ R r, pS (S R) (L (φ R)) (b R r) = bT (L ∘ φ) (is r) R := fun R r => unit_pS (hinj R) (hm R r) _
  have h4 : Tendsto (fun R => Δ R (φ R)) atTop (𝓝 0) := n3_squeeze fun R => (h3 R).1
  have h5 := (act_line W1 hX (hL := hLφ) (hA hLφ) is).add ((act_line W0 hX (hL := hLφ) (hA hLφ) is).const_smul a₁)
  refine ((h4.add h5).congr fun R => ?_).trans (le_of_eq (by rw [zero_add]))
  have cF := lhs_c2 O hd7 (hsF (φ R)) (hinj R) (α R) (b R)
  have c1 := lhs_c2 O hd7 (hsW W1 (φ R)) (hinj R) (α R) (b R)
  have c0 := lhs_c2 O hd7 (hsW W0 (φ R)) (hinj R) (α R) (b R)
  have eW : ∀ {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (s : ℝ),
      dirDeriv (fun B => W.onTorus (expMul B (expField (s • pS (S R) (L (φ R)) (α R))))) 0 (fun r => projLink (L (φ R)) (is r).1)
        (fun r => lieBasis N (is r).2) = iteratedFDeriv ℝ (d + 1) (fun B => W.onTorus (expMul B (expField (s • pS (S R) (L (φ R)) (α R))))) 0
          fun r => pS (S R) (L (φ R)) (b R r) := fun W s => by
    rw [dirDeriv_eq_iter ((hsW W (φ R) _).of_le (by exact_mod_cast Nat.le_add_right (d + 1) 2))]
    exact congrArg _ (funext fun r => (hb R r).symm)
  simp only [eW, ← hb]
  rw [← tT_const_mul, ← tT_add c1 (contDiffAt_const.mul c0)]
  refine (tT_add ?_ (c1.add (contDiffAt_const.mul c0))).symm.trans (tT_congr (Eventually.of_forall fun s => ?_))
  · exact lhs_c2 O hd7 (F := fun U => F (φ R) U - V (φ R) U) (fun U => (hsF (φ R) U).sub (hsV (φ R) U)) (hinj R) (α R) (b R)
  · have o : ∀ {G : Field (Torus (L (φ R))) (Lie N) → ℝ}, ContDiffAt ℝ (d + 1 + 2 : ℕ) G 0 → ContDiffAt ℝ (d + 1 : ℕ) G 0 := fun h =>
      h.of_le (by exact_mod_cast Nat.le_add_right (d + 1) 2)
    exact it_comb (o (hsF (φ R) _)) (o (hsW W1 (φ R) _)) (o (hsW W0 (φ R) _)) a₁ _

end YMFlow.M3.Proofs.Retained
