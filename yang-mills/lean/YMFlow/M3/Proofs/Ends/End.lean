module

public import YMFlow.M3.Proofs.Ends.Gh3
public import YMFlow.M3.Proofs.Ends.Core

/-!
# l.ends, helper: the functional at an end as gapped, mixed and retained parts

`fC_mat`: the functional with the line `r + g` minus half the pairing of the tadpoles is the matrix functional `mat` with the gapped ghosts, plus the retained
ghosts. `tadT_eq`, `pair_pai`: the tadpole and its pairing in `ℝ[t]/(t³)`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I : Type}

theorem sc_sub {D D' : (I → S × LieIdx N) → T3} {k : I} (h : Sc cp k fun g => D g + D' g) (h' : Sc cp k D) : Sc cp k D' := by
  have := Sm.sub (f := fun g : {g : I → S × LieIdx N // cp (g k).1 = 0} => D g.1 + D' g.1) h h'
  simp only [add_sub_cancel_left] at this
  exact this

theorem dn_wt {ψ₂ : (Fin 2 → S) → ℝ} (hi : ∀ u s, ψ₂ (fun r => dS.shift u (s r)) = ψ₂ s) (hb : ∀ s, |ψ₂ s| ≤ 1) {D : (Fin 2 → S × LieIdx N) → T3}
    (h : Dn dS D) : Dn dS fun x => ψ₂ (fun r => (x r).1) • D x :=
  h.smul hi (B := 1) (L := 0) zero_le_one fun g => by simpa using hb _

section Mat

variable {V : (Fin 3 → S × LieIdx N) → T3} {V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3} {w δ₀ δ₁ γ₀ γ₁ g r : (Fin 2 → S × LieIdx N) → T3}
  {P p : S × LieIdx N → T3} {ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ} {ψ₂ : (Fin 2 → S) → ℝ}

/-- **The functional with the line `r + g`**: the matrix functional with the gapped ghosts `δ₀`, `γ₀`, and the retained ghosts `δ₁`, `γ₁`. -/
theorem fC_mat (hS : StOk N dS cp) (hw : Vx X dS w) (h0 : Vx X dS δ₀) (h0' : Vx X dS γ₀) (hg : Vx X dS g) (hr : Tp X dS r)
    (hi : ∀ u s, ψ₂ (fun r => dS.shift u (s r)) = ψ₂ s) (hb : ∀ s, |ψ₂ s| ≤ 1)
    (hF : FcS cp V V' w (fun x => δ₀ x + δ₁ x) (fun x => γ₀ x + γ₁ x) ψ ψ₂ fun x => r x + g x)
    (hP : pai cp g P P = pai cp g (fun i => p i + (1 / 2 : ℝ) • tad V r i) fun i => p i + (1 / 2 : ℝ) • tad V r i) :
    fC cp V V' w (fun x => δ₀ x + δ₁ x) (fun x => γ₀ x + γ₁ x) ψ ψ₂ (fun x => r x + g x) + (-(1 / 2) : ℝ) • pai cp g P P =
      mat cp V V' (fun x => w x + (-1 : ℝ) • δ₀ x) γ₀ p g ψ ψ₂ r +
        ((-(1 / 2) : ℝ) • qd cp δ₁ (fun x => r x + g x) + (1 / 2 : ℝ) • wqd cp ψ₂ γ₁ fun x => r x + g x) := by
  have hl : Tp X dS fun x => r x + g x := hr.add hg.tp
  have e1 : qd cp (fun x => w x + (-1 : ℝ) • δ₀ x) (fun x => r x + g x) = qd cp w (fun x => r x + g x) + (-1 : ℝ) • qd cp δ₀ fun x => r x + g x := by
    rw [qd_add hS hw (h0.const (-1)) hl, qd_const hS h0 hl]
  have d0 : Sc cp (0 : Fin 2) fun x => δ₀ x * (r x + g x) := (Dn.of h0 hl).sc hS 0
  have e2 : qd cp (fun x => δ₀ x + δ₁ x) (fun x => r x + g x) = qd cp δ₀ (fun x => r x + g x) + qd cp δ₁ fun x => r x + g x := by
    have hd := hF.d
    simp only [add_mul] at hd
    have := (Ends.cs_add d0 (sc_sub hd d0)).2
    unfold qd
    simp only [add_mul]
    exact this
  have g0 : Sc cp (0 : Fin 2) fun x => ψ₂ (fun r => (x r).1) • (γ₀ x * (r x + g x)) := (dn_wt hi hb (Dn.of h0' hl)).sc hS 0
  have e3 : wqd cp ψ₂ (fun x => γ₀ x + γ₁ x) (fun x => r x + g x) = wqd cp ψ₂ γ₀ (fun x => r x + g x) + wqd cp ψ₂ γ₁ fun x => r x + g x := by
    have hd := hF.g
    simp only [add_mul, smul_add] at hd
    have := (Ends.cs_add g0 (sc_sub hd g0)).2
    unfold wqd
    simp only [add_mul, smul_add]
    exact this
  have e4 : cub cp V ψ ![fun x => r x + g x, fun x => r x + g x, fun x => r x + g x] = cub cp V ψ fun _ => fun x => r x + g x := by
    unfold cub
    simp only [L3_eq]
    rfl
  unfold fC low mat
  rw [e1, e2, e3, e4, hP]
  module

end Mat

/-! ## The tadpole -/

section Tadpole

variable {Gp C CG : Type} {Sp : LoopSpace (S × LieIdx N) Gp C CG} {G : Fin 3 → S × LieIdx N → S × LieIdx N → ℝ} {Nk : Fin 3 → Gp → S × LieIdx N → ℝ}

/-- The ghost part of the tadpole. -/
@[expose] def gt {F : Type} (D1 : F → F → Gp → T3) (M : Gp → F → T3) (i : F) : T3 := ∑' p : Gp × F, M p.1 p.2 * D1 i p.2 p.1

/-- The tadpole as a power series. -/
@[expose] def tdp (Sp : LoopSpace (S × LieIdx N) Gp C CG) (G : Fin 3 → S × LieIdx N → S × LieIdx N → ℝ) (Nk : Fin 3 → Gp → S × LieIdx N → ℝ)
    (i : S × LieIdx N) : T3 := T3.mk fun n => Sp.tadpole G Nk i n

private theorem swp : Function.Bijective fun p : (S × LieIdx N) × (S × LieIdx N) => (![p.2, p.1] : Fin 2 → S × LieIdx N) :=
  ⟨fun _ _ e => Prod.ext (congrFun e 1) (congrFun e 0), fun y => ⟨(y 1, y 0), vec2 y⟩⟩

theorem tad_par (hs : ∀ a b, ln G ![a, b] = ln G ![b, a]) (i : S × LieIdx N) :
    ((Sm fun y : Fin 2 → S × LieIdx N => spV Sp ![i, y 0, y 1] * ln G y) ↔
      Sm fun p : (S × LieIdx N) × (S × LieIdx N) => tl G p.1 p.2 * T3.mk (Sp.phiV 3 ![i, p.2, p.1])) ∧
    tad (spV Sp) (ln G) i = ∑' p : (S × LieIdx N) × (S × LieIdx N), tl G p.1 p.2 * T3.mk (Sp.phiV 3 ![i, p.2, p.1]) := by
  have e : ∀ p : (S × LieIdx N) × (S × LieIdx N), spV Sp ![i, (![p.2, p.1] : Fin 2 → S × LieIdx N) 0, (![p.2, p.1] : Fin 2 → S × LieIdx N) 1] * ln G ![p.2, p.1] =
      tl G p.1 p.2 * T3.mk (Sp.phiV 3 ![i, p.2, p.1]) := fun p => by
    rw [hs p.2 p.1, mul_comm]; rfl
  constructor
  · constructor
    · intro h
      exact (Sm.comp_inj h swp.1).congr fun p => congrArg n3 (e p)
    · intro h
      refine ((Equiv.ofBijective _ swp).summable_iff (f := fun y : Fin 2 → S × LieIdx N => n3 (spV Sp ![i, y 0, y 1] * ln G y))).1 ?_
      exact Summable.congr h fun p => (congrArg n3 (e p)).symm
  · unfold tad
    rw [← (Equiv.ofBijective _ swp).tsum_eq]
    exact tsum_congr e

/-- **The tadpole.** -/
theorem tdp_eq (hs : ∀ a b, ln G ![a, b] = ln G ![b, a]) (i : S × LieIdx N) (h1 : Sm fun y : Fin 2 → S × LieIdx N => spV Sp ![i, y 0, y 1] * ln G y)
    (h2 : Sm fun p : Gp × (S × LieIdx N) => tl Nk p.1 p.2 * sD1 Sp i p.2 p.1) :
    tdp Sp G Nk i = T3.mk (Sp.wV 1 ![i]) + (1 / 2 : ℝ) • tad (spV Sp) (ln G) i - gt (sD1 Sp) (tl Nk) i := by
  rw [(tad_par hs i).2]
  exact tad_T3 Sp G Nk i ((tad_par hs i).1.1 h1) h2

end Tadpole

/-! ## The pairing of the tadpoles with `𝒢∘` -/

theorem kf_blk_ne {Go : TKer N (Link ℤ) (Link ℤ)} {x : Fin 2 → JLab N} (h : kf (TKer.jblock Go 0 0 0) x ≠ 0) : ∃ p q : FLab N, ![Lib.Graphs.jl p, Lib.Graphs.jl q] = x := by
  rcases h0 : x 0 with ⟨e | e, α⟩ <;> rcases h1 : x 1 with ⟨e' | e', α'⟩
  · exact ⟨(e, α), (e', α'), by rw [← vec2 x, h0, h1]; rfl⟩
  all_goals exact absurd (by unfold kf; rw [h0, h1]; rfl) h

theorem pair_pai {b : ℕ} (hb : 0 < b) {Go : TKer N (Link ℤ) (Link ℤ)} {T : JLab N → Fin 3 → ℝ}
    (hs : Sc (jCellPt b) (0 : Fin 2) fun x : Fin 2 → JLab N => T3.mk (T (x 0)) * kf (TKer.jblock Go 0 0 0) x * T3.mk (T (x 1))) (n : Fin 3) :
    ∑' p : (((Dir → Fin b) × Dir) × LieIdx N) × FLab N,
      coefProd ![fun m => T ((Sum.inl (fineCellLab b p.1).1, (fineCellLab b p.1).2)) m,
        fun m => Go m (fineCellLab b p.1).1 p.2.1 (fineCellLab b p.1).2 p.2.2, fun m => T (Sum.inl p.2.1, p.2.2) m] n =
      (pai (jCellPt b) (kf (TKer.jblock Go 0 0 0)) (fun i => T3.mk (T i)) fun i => T3.mk (T i)) n := by
  have hC := cellMap_joint (N := N) hb
  refine cs_coef (D := fun x : Fin 2 → JLab N => T3.mk (T (x 0)) * kf (TKer.jblock Go 0 0 0) x * T3.mk (T (x 1)))
    (fun p : (((Dir → Fin b) × Dir) × LieIdx N) × FLab N => ![Lib.Graphs.jl (fineCellLab b p.1), Lib.Graphs.jl p.2]) (fun p q e => ?_) (fun p => ?_) (fun g hg hD => ?_) hs fun p => ?_
  · have e0 := congrFun e 0
    have h := hC.inj (a₁ := (.inl p.1.1, p.1.2)) (a₂ := (.inl q.1.1, q.1.2)) e0
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (Prod.ext (Sum.inl_injective h1) h2) (fl_inj' (congrFun e 1))
  · exact hC.zero (.inl p.1.1, p.1.2)
  · obtain ⟨p, q, rfl⟩ := kf_blk_ne (right_ne_zero_of_mul (left_ne_zero_of_mul hD))
    obtain ⟨⟨c | c, α⟩, hc⟩ := hC.surj _ hg
    · exact ⟨((c, α), q), congrArg (fun z : JLab N => (![z, Lib.Graphs.jl q] : Fin 2 → JLab N)) hc⟩
    · exact absurd (congrArg (fun z : JLab N => z.1) hc) (by simp [jointCell, Lib.Graphs.jl])
  · rw [T3.coefProd_three]; rfl

theorem pai_congr {g : (Fin 2 → S × LieIdx N) → T3} {P P' : S × LieIdx N → T3} (h : ∀ x, g x ≠ 0 → P (x 0) = P' (x 0) ∧ P (x 1) = P' (x 1)) :
    pai cp g P P = pai cp g P' P' := by
  unfold pai
  refine congrArg _ (funext fun x => ?_)
  by_cases q : g x = 0
  · rw [q, mul_zero, zero_mul, mul_zero, zero_mul]
  · rw [(h x q).1, (h x q).2]

end YMFlow.M3.Proofs.Ends
