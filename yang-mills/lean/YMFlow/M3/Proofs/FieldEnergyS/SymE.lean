module

public import YMFlow.M3.Proofs.FieldEnergyS.SymS
public import YMFlow.M3.Proofs.FieldEnergyS.CT
public import YMFlow.Lib.Haar.RJ1

/-!
# l.fieldenergy, Part B: the symmetries of the density as a function of the coarse field

`E_y(B) = eB … (cellAt y) B`. `CSeq.eB_shift`: `E_y(B) = E_0(θ_y B)` near `B = 0`. `CSeq.eB_gauge`: `E_y(B') = E_y(B)` when
`exp(B') = g exp(B)` for small `B`, `B'` and a gauge transformation `g` which moves `U_*(exp B)` inside the region.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj}
  {r r' : ℝ} {Lc : ℕ → ℕ+} {UZ : Field ℤ (SU N) → Field ℤ (SU N)}
  {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- The coarse fields at which the symmetries are used. -/
structure GoodB (K : Construction N ε) (W0 W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) (G : GaugeCond N T TT) (r r' δ : ℝ)
    {Lc : ℕ → ℕ+} (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)) (m : ℕ)
    (B : Field (Torus (Lc m)) (Lie N)) : Prop where
  near : ∀ f, absSU (expField B f) ≤ r'
  pl : ∀ p, absSU (hol (UT m (expField B)) p) ≤ δ
  pl0 : ∀ p, absSU (hol (UT m (expField B)) p) < K.δ₀
  sz : ∀ e, absSU (UT m (expField B) e) ≤ r / 2
  sm : VSm K W0 W1 W2 H (expField B) (UT m (expField B)) (G.tgT (YMFlow.Lib.Critical.fS K Lc m)) (G.onT (YMFlow.Lib.Critical.fS K Lc m))
  det : ∀ [Fintype {τ // (G.tgT (YMFlow.Lib.Critical.fS K Lc m)).comp τ}], ∀ᶠ A in 𝓝 (0 : Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (Lie N)),
    (mR (G.tgT (YMFlow.Lib.Critical.fS K Lc m)) (G.onT (YMFlow.Lib.Critical.fS K Lc m)) K.b (UT m (expField B)) A).det ≠ 0

variable (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C) (W1 W2 : LocalAction N c₀ Cj)
  (H : HaarChart N)
include h g

theorem CSeq.good_ev (m : ℕ) : ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), GoodB K W0 W1 W2 H G r r' δ UT m B := by
  obtain ⟨ρ, hρ, hsm⟩ := vsm_near (Cj := Cj) (c := c₀) K H (YMFlow.Lib.Critical.fS_cp (K := K) (Lc := Lc) m)
  have hN := YMFlow.Lib.Critical.hN1 K
  have hc := (h.gB_smooth m).continuousAt
  have h0 := h.gB_zero H m
  have e1 : ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), ‖YMFlow.Lib.Critical.gB K UT m B‖ < ρ :=
    hc.norm.eventually (gt_mem_nhds (by beta_reduce; rw [h0, norm_zero]; exact hρ))
  have e2 : ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), ‖B‖ < ρ :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by beta_reduce; rw [norm_zero]; exact hρ))
  have hp : ∀ x : ℝ, 0 < x → ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), ∀ p, absSU (hol (expField (YMFlow.Lib.Critical.gB K UT m B)) p) < x := by
    intro x hx
    refine eventually_all.2 fun p => ?_
    have h4 : ContinuousAt (fun B => absSU (hol (expField (YMFlow.Lib.Critical.gB K UT m B)) p)) 0 :=
      (YMFlow.Lib.Taylor.continuous_absSU_hol p).continuousAt.comp hc
    refine h4.eventually (gt_mem_nhds ?_)
    have h6 : hol (expField (YMFlow.Lib.Critical.gB K UT m 0)) p = 1 := by
      rw [h0, show expField (0 : Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (Lie N)) = 1 from by
        funext e; simp [expField, YMFlow.Lib.SUChart.expSU_zero']]
      simp [hol]
    beta_reduce
    rw [h6, YMFlow.Lib.Critical.absSU_one hN]
    exact hx
  have e3 : ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), ‖YMFlow.Lib.Critical.gB K UT m B‖ < r / 2 :=
    hc.norm.eventually (gt_mem_nhds (by beta_reduce; rw [h0, norm_zero]; have := h.r0; linarith))
  have hfin := g.ok.finite g.hL m
  filter_upwards [h.near_B m, h.gB_exp m, e1, e2, hp δ g.δ0, hp K.δ₀ K.δ₀_pos, e3] with B b1 b2 b3 b4 b5 b6 b7
  have b5' : ∀ p, absSU (hol (expField (YMFlow.Lib.Critical.gB K UT m B)) p) ≤ δ := fun p => (b5 p).le
  refine ⟨b1, by rw [← b2]; exact b5', by rw [← b2]; exact b6, fun e => ?_, ?_, ?_⟩
  · rw [← b2]
    exact (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans ((norm_le_pi_norm _ e).trans b7.le)
  · rw [← b2]
    exact hsm W0 W1 W2 _ _ hfin (g.onT m) _ _ b3 b4 b5'
  · intro _
    rw [← b2]
    exact (logdet_smooth (g.onT m) b5').2

variable {h g W1 W2 H}

/-- **The translations.** -/
theorem CSeq.eB_shift (hu : YMFlow.Lib.Critical.Uniq K W0 r r' UT)
    (htg : ∀ m, ∀ v : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)), InCoarseT K.b v → ∀ τ, (G.tgT (YMFlow.Lib.Critical.fS K Lc m)).comp ((G.tgT (YMFlow.Lib.Critical.fS K Lc m)).shift v τ) ↔
      (G.tgT (YMFlow.Lib.Critical.fS K Lc m)).comp τ) {m : ℕ} {B : Field (Torus (Lc m)) (Lie N)} (hB : GoodB K W0 W1 W2 H G r r' δ UT m B)
    (y : Pt (Torus (Lc m))) :
    eB K W0 W1 W2 H G UT m (cellAt K Lc m 0) (translate y B) = eB K W0 W1 W2 H G UT m (cellAt K Lc m y) B := by
  haveI := g.ok.finite g.hL m
  haveI := Fintype.ofFinite {τ // (G.tgT (YMFlow.Lib.Critical.fS K Lc m)).comp τ}
  have hL := YMFlow.Lib.Critical.fS_cp (K := K) (Lc := Lc) m
  have e1 : expField (translate y B) = translate y (expField B) := rfl
  have hcr := critical_translate K W0 hL y (h.famT m _ hB.near)
  have e2 : UT m (translate y (expField B)) = translate (coarsePt hL y) (UT m (expField B)) :=
    (hu m _ (fun f => hB.near _) _ hcr).symm
  have hcov := cov_translate (W0 := W0) (W1 := W1) (W2 := W2) (H := H) hL y (g.onT m) hB.pl (htg m _ (YMFlow.Lib.Critical.inCoarseT_cp hL y))
    (expField B) (cellAt K Lc m y)
  have hpl' : ∀ p, absSU (hol (translate (coarsePt hL y) (UT m (expField B))) p) ≤ δ := fun p => by
    rw [YMFlow.Lib.Haar.hol_translate]; exact hB.pl _
  have e3 : (fun x => cellAt K Lc m y (x + coarsePt hL y)) = cellAt K Lc m 0 := by
    funext x
    unfold cellAt
    rw [cellT_add hL]
    exact propext (by constructor <;> intro h' <;> simpa using h')
  have key := hcov.eT_eq (g.onT m) hB.pl hpl' hB.det hB.sm
  rw [e3] at key
  unfold eB
  rw [e1, e2]
  exact key

/-- **The gauge transformations.** -/
theorem CSeq.eB_gauge (hu : YMFlow.Lib.Critical.Uniq K W0 r r' UT) {m : ℕ} {B B' : Field (Torus (Lc m)) (Lie N)}
    (hB : GoodB K W0 W1 W2 H G r r' δ UT m B) (hB' : ∀ f, absSU (expField B' f) ≤ r') (w : Gauge (Torus (Lc m)) N)
    (hw : expField B' = gaugeAct w (expField B))
    (hr : ∀ e, absSU (gaugeAct (fun x => w (M2.cellT K.b (Lc m) x)) (UT m (expField B)) e) ≤ r)
    (χ : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)) → Prop) :
    eB K W0 W1 W2 H G UT m χ B' = eB K W0 W1 W2 H G UT m χ B := by
  haveI := g.ok.finite g.hL m
  haveI := Fintype.ofFinite {τ // (G.tgT (YMFlow.Lib.Critical.fS K Lc m)).comp τ}
  have hL := YMFlow.Lib.Critical.fS_cp (K := K) (Lc := Lc) m
  set gf : Gauge (Torus (YMFlow.Lib.Critical.fS K Lc m)) N := fun x => w (M2.cellT K.b (Lc m) x)
  have hg : ∀ y, gf (coarsePt hL y) = w y := fun y => by
    have h1 := cellT_add hL 0 y
    rw [zero_add, YMFlow.Lib.Critical.cellT_zero, zero_add] at h1
    exact congrArg w h1
  have ht : TreeConst K.b gf := fun e he => by
    refine congrArg w ?_
    have h1 := YMFlow.Lib.Taylor.cellBase_add_unit hL e.1 e.2 (by
      have h2 : (((e.1 e.2).val : ℕ) : ℤ) % (K.b : ℤ) + 1 < K.b := he.1
      rw [← Int.natCast_mod] at h2
      exact_mod_cast h2)
    exact h1.symm
  have hcr := critical_gauge K W0 hL hg ht hB.pl0 (h.famT m _ hB.near) hr
  have e2 : UT m (gaugeAct w (expField B)) = gaugeAct gf (UT m (expField B)) :=
    (hu m _ (fun f => by rw [← hw]; exact hB' f) _ hcr).symm
  have hcov := cov_gauge (W0 := W0) (W1 := W1) (W2 := W2) (H := H) hL hg (g.onT m) hB.pl hB.pl0 (expField B) χ
  have hpl' : ∀ p, absSU (hol (gaugeAct gf (UT m (expField B))) p) ≤ δ := fun p => by
    rw [YMFlow.Lib.Misc.hol_gaugeAct, YMFlow.Lib.Resolvent.absSU_conj]; exact hB.pl p
  unfold eB
  rw [hw, e2]
  exact hcov.eT_eq (g.onT m) hB.pl hpl' hB.det hB.sm

end YMFlow.M3.Proofs.FieldEnergyS
