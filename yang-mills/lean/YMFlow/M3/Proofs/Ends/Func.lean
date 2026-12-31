module

public import YMFlow.M3.Proofs.Ends.Trans
public import YMFlow.M3.Proofs.Ends.SplitC
public import YMFlow.Lib.Ward.Ward08

/-!
# l.ends, helper: the functional as a sum per cell

The two-loop functional of a space of fields, whose sums converge absolutely, is the coefficient of a sum of graphs per cell (`func_cs`). The ghosts enter through
the functions `gg2`, `gg1` of two slots, the traces `Tr(𝒩𝒟_{ij})` and `Tr(𝒩𝒟_i𝒩𝒟_j)`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I P : Type}

/-- A sum per cell through an enumeration of all configurations of the cell. -/
theorem cs_par {k : I} {D : (I → S × LieIdx N) → T3} (ι : P → I → S × LieIdx N) (hi : Function.Injective ι) (h0 : ∀ p, cp (ι p k).1 = 0)
    (hr : ∀ g, cp (g k).1 = 0 → ∃ p, ι p = g) (hs : Sm fun p => D (ι p)) : Sc cp k D ∧ cs cp k D = ∑' p, D (ι p) := by
  let e : P ≃ {g : I → S × LieIdx N // cp (g k).1 = 0} := Equiv.ofBijective (fun p => ⟨ι p, h0 p⟩)
    ⟨fun p q h => hi (congrArg Subtype.val h), fun g => by obtain ⟨p, hp⟩ := hr g.1 g.2; exact ⟨p, Subtype.ext hp⟩⟩
  constructor
  · have h := hs.comp_inj e.symm.injective
    have q : (fun g : {g : I → S × LieIdx N // cp (g k).1 = 0} => D (ι (e.symm g))) = fun g => D g.1 := funext fun g =>
      congrArg D (congrArg Subtype.val (e.apply_symm_apply g))
    rw [q] at h; exact h
  · rw [cs_eq, ← e.tsum_eq]; rfl

section Ghost

variable {F Gp : Type}

/-- `Tr(𝒩𝒟_{ij})`. -/
@[expose] def gg2 (D2 : (Fin 2 → F) → F → Gp → T3) (M : Gp → F → T3) (x : Fin 2 → F) : T3 := ∑' p : Gp × F, M p.1 p.2 * D2 x p.2 p.1

/-- `Tr(𝒩𝒟_i𝒩𝒟_j)`. -/
@[expose] def gg1 (D1 : F → F → Gp → T3) (M : Gp → F → T3) (x : Fin 2 → F) : T3 :=
  ∑' p : Gp × F × Gp × F, M p.1 p.2.1 * D1 (x 0) p.2.1 p.2.2.1 * (M p.2.2.1 p.2.2.2 * D1 (x 1) p.2.2.2 p.1)

/-- The sums of `gg2` and `gg1` converge. -/
structure GhSm (D2 : (Fin 2 → F) → F → Gp → T3) (D1 : F → F → Gp → T3) (M : Gp → F → T3) : Prop where
  two : ∀ x, Sm fun p : Gp × F => M p.1 p.2 * D2 x p.2 p.1
  one : ∀ x : Fin 2 → F, Sm fun p : Gp × F × Gp × F => M p.1 p.2.1 * D1 (x 0) p.2.1 p.2.2.1 * (M p.2.2.1 p.2.2.2 * D1 (x 1) p.2.2.2 p.1)

end Ghost

/-- The graphs of the first line and the cubic graph, for given vertices and one line. -/
@[expose] def low (cp : S → Pt ℤ) (V : (Fin 3 → S × LieIdx N) → T3) (V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3) (W : (Fin 2 → S × LieIdx N) → T3)
    (ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ) (G : (Fin 2 → S × LieIdx N) → T3) : T3 :=
  (1 / 2 : ℝ) • qd cp W G + (1 / 8 : ℝ) • qua cp V' G G + (-(1 / 12) : ℝ) • cub cp V ψ ![G, G, G]

/-- The graphs of the functional with the vertices `V`, `V'`, `w`, the ghosts `δ`, `γ` and the line `G`. -/
@[expose] def fC (cp : S → Pt ℤ) (V : (Fin 3 → S × LieIdx N) → T3) (V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3) (w δ γ : (Fin 2 → S × LieIdx N) → T3)
    (ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ) (ψ₂ : (Fin 2 → S) → ℝ) (G : (Fin 2 → S × LieIdx N) → T3) : T3 :=
  low cp V V' w ψ G + (-(1 / 2) : ℝ) • qd cp δ G + (1 / 2 : ℝ) • wqd cp ψ₂ γ G

/-- The sums of `fC` converge. -/
structure FcS (cp : S → Pt ℤ) (V : (Fin 3 → S × LieIdx N) → T3) (V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3) (w δ γ : (Fin 2 → S × LieIdx N) → T3)
    (ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ) (ψ₂ : (Fin 2 → S) → ℝ) (G : (Fin 2 → S × LieIdx N) → T3) : Prop where
  c : Sc cp (.inl 0 : Fin 3 ⊕ Fin 3) fun z => ψ (fun r => (z r).1) • (VV V z * L3 ![G, G, G] z)
  q : Sc cp (.inl 0 : Fin 2 ⊕ Fin 2) fun z => V' z * (G (fun r => z (.inl r)) * G fun r => z (.inr r))
  w : Sc cp (0 : Fin 2) fun x => w x * G x
  d : Sc cp (0 : Fin 2) fun x => δ x * G x
  g : Sc cp (0 : Fin 2) fun x => ψ₂ (fun r => (x r).1) • (γ x * G x)

variable {Gp C CG : Type} (Sp : LoopSpace (S × LieIdx N) Gp C CG)

@[expose] def sD2 (x : Fin 2 → S × LieIdx N) (k : S × LieIdx N) (φ : Gp) : T3 := T3.mk (Sp.dV 2 x k φ)
@[expose] def sD1 (i k : S × LieIdx N) (φ : Gp) : T3 := T3.mk (Sp.dV 1 ![i] k φ)

variable {Sp} {G : Fin 3 → S × LieIdx N → S × LieIdx N → ℝ} {Nk : Fin 3 → Gp → S × LieIdx N → ℝ} {ψ : (Dir → ℝ) → ℝ}

/-- **The functional as a sum per cell.** -/
theorem func_cs (hC : CellMap cp Sp.cell) (hA : Sp.AbsConv G Nk ψ) (hgh : GhSm (sD2 Sp) (sD1 Sp) (tl Nk)) (hs : ∀ a b, ln G ![a, b] = ln G ![b, a])
    {ψ' : (Fin 3 ⊕ Fin 3 → S) → ℝ} {ψ₂ : (Fin 2 → S) → ℝ} (hψ : ∀ s, ψ' s = ψ (cen dS (fun r => s (.inl r)) - cen dS fun r => s (.inr r)))
    (hψ₂ : ∀ s, ψ₂ s = ψ (dS.pos (s 0) - dS.pos (s 1))) (hp : ∀ i, Sp.pos i = dS.pos i.1) :
    FcS cp (spV Sp) (spQ Sp) (spW Sp) (gg2 (sD2 Sp) (tl Nk)) (gg1 (sD1 Sp) (tl Nk)) ψ' ψ₂ (ln G) ∧
      ∀ n, Sp.functional G Nk ψ n = (fC cp (spV Sp) (spQ Sp) (spW Sp) (gg2 (sD2 Sp) (tl Nk)) (gg1 (sD1 Sp) (tl Nk)) ψ' ψ₂ (ln G)) n := by
  -- the parametrisation of two slots
  let p2 : C × (S × LieIdx N) → Fin 2 → S × LieIdx N := fun p => ![Sp.cell p.1, p.2]
  have i2 : Function.Injective p2 := fun p q e => Prod.ext (hC.inj (congrFun e 0)) (congrFun e 1)
  have r2 : ∀ g : Fin 2 → S × LieIdx N, cp (g 0).1 = 0 → ∃ p, p2 p = g := fun g hg => by
    obtain ⟨c, hc⟩ := hC.surj _ hg
    exact ⟨(c, g 1), by show ![Sp.cell c, g 1] = g; rw [hc]; exact vec2 g⟩
  -- the vertex `𝒲''`
  have sw : Sm fun p => spW Sp (p2 p) * ln G (p2 p) := Sm.of_abs fun n => (hA.2 n).2.1.congr fun p => by
    rw [T3.coefProd_two]
    exact congrArg (fun y : T3 => |(T3.mk (Sp.wV 2 ![Sp.cell p.1, p.2]) * y) n|) (hs p.2 (Sp.cell p.1))
  obtain ⟨cw, -⟩ := cs_par (D := fun x => spW Sp x * ln G x) p2 i2 (fun p => hC.zero p.1) r2 sw
  -- the quartic vertex
  have cq : Sc cp (.inl 0 : Fin 2 ⊕ Fin 2) fun z => spQ Sp z * (ln G (fun r => z (.inl r)) * ln G fun r => z (.inr r)) := by
    refine (cs_par (fun p : C × (Fin 3 → S × LieIdx N) => Sum.elim ![Sp.cell p.1, p.2 0] ![p.2 1, p.2 2]) (fun p q e => ?_)
      (fun p => hC.zero p.1) (fun g hg => ?_) (Sm.of_abs fun n => (hA.2 n).2.2.1.congr fun p => ?_)).1
    · refine Prod.ext (hC.inj (congrFun e (.inl 0))) (funext fun r => ?_)
      fin_cases r
      exacts [congrFun e (.inl 1), congrFun e (.inr 0), congrFun e (.inr 1)]
    · obtain ⟨c, hc⟩ := hC.surj _ hg
      refine ⟨(c, ![g (.inl 1), g (.inr 0), g (.inr 1)]), funext fun r => ?_⟩
      rcases r with r | r <;> fin_cases r
      exacts [hc, rfl, rfl, rfl]
    · rw [T3.coefProd_three, mul_assoc]; rfl
  -- the cubic graph
  have cc : Sc cp (.inl 0 : Fin 3 ⊕ Fin 3) fun z => ψ' (fun r => (z r).1) • (VV (spV Sp) z * L3 ![ln G, ln G, ln G] z) := by
    refine (cs_par (fun p : C × (Fin 5 → S × LieIdx N) => Sum.elim ![Sp.cell p.1, p.2 0, p.2 1] ![p.2 2, p.2 3, p.2 4]) (fun p q e => ?_)
      (fun p => hC.zero p.1) (fun g hg => ?_) (Sm.of_abs fun n => (hA.1 n).1.congr fun p => ?_)).1
    · refine Prod.ext (hC.inj (congrFun e (.inl 0))) (funext fun r => ?_)
      fin_cases r
      exacts [congrFun e (.inl 1), congrFun e (.inl 2), congrFun e (.inr 0), congrFun e (.inr 1), congrFun e (.inr 2)]
    · obtain ⟨c, hc⟩ := hC.surj _ hg
      refine ⟨(c, ![g (.inl 1), g (.inl 2), g (.inr 0), g (.inr 1), g (.inr 2)]), funext fun r => ?_⟩
      rcases r with r | r <;> fin_cases r
      exacts [hc, rfl, rfl, rfl, rfl, rfl]
    · unfold LoopPhi.cubicSummand
      simp only [hp]
      rw [T3.smul_apply, hψ, T3.coefProd_five, L3_eq]
      refine congrArg abs (congrArg₂ (· * ·) rfl (congrArg (fun y : T3 => y n) ?_))
      rw [mul_assoc, mul_assoc, ← mul_assoc (T3.mk _) (T3.mk _) (T3.mk _)]
      rfl
  -- the ghosts
  have e2 : ∀ p : (C × (S × LieIdx N)) × (Gp × (S × LieIdx N)), ∀ n : Fin 3,
      coefProd ![fun m => Nk m p.2.1 p.2.2, Sp.dV 2 ![Sp.cell p.1.1, p.1.2] p.2.2 p.2.1, fun m => G m (Sp.cell p.1.1) p.1.2] n =
        ((tl Nk p.2.1 p.2.2 * sD2 Sp (p2 p.1) p.2.2 p.2.1) * ln G (p2 p.1)) n := fun p n => by rw [T3.coefProd_three]; rfl
  have sd : Sm fun p : (C × (S × LieIdx N)) × (Gp × (S × LieIdx N)) => (tl Nk p.2.1 p.2.2 * sD2 Sp (p2 p.1) p.2.2 p.2.1) * ln G (p2 p.1) :=
    Sm.of_abs fun n => by
      have h := (hA.2 n).2.2.2.comp_injective (Equiv.prodAssoc C (S × LieIdx N) (Gp × (S × LieIdx N))).injective
      exact h.congr fun p => congrArg abs (e2 p n)
  have fd : ∀ x, ∑' p : Gp × (S × LieIdx N), (tl Nk p.1 p.2 * sD2 Sp x p.2 p.1) * ln G x = gg2 (sD2 Sp) (tl Nk) x * ln G x := fun x =>
    (hgh.two x).summable.tsum_mul_right _
  have sd' : Sm fun p => gg2 (sD2 Sp) (tl Nk) (p2 p) * ln G (p2 p) := by
    have h := sd.iter
    simp only [fd] at h
    exact h
  obtain ⟨cd, qd'⟩ := cs_par (D := fun x => gg2 (sD2 Sp) (tl Nk) x * ln G x) p2 i2 (fun p => hC.zero p.1) r2 sd'
  have kd : ∀ n : Fin 3, ∑' p : C × (S × LieIdx N) × Gp × (S × LieIdx N),
      coefProd ![fun m => Nk m p.2.2.1 p.2.2.2, Sp.dV 2 ![Sp.cell p.1, p.2.1] p.2.2.2 p.2.2.1, fun m => G m (Sp.cell p.1) p.2.1] n =
        (qd cp (gg2 (sD2 Sp) (tl Nk)) (ln G)) n := fun n => by
    rw [← (Equiv.prodAssoc C (S × LieIdx N) (Gp × (S × LieIdx N))).tsum_eq]
    refine (tsum_of_sm (n := n) sd fun p => e2 p n).trans (congrArg (fun y : T3 => y n) ?_)
    unfold qd
    rw [qd', sd.tsum_prod]
    exact tsum_congr fun p => fd (p2 p)
  have e1 : ∀ p : (C × (S × LieIdx N)) × (Gp × (S × LieIdx N) × Gp × (S × LieIdx N)), ∀ n : Fin 3,
      Sp.toLoopGauge.ghostSummand ψ Nk Nk G n ((Equiv.prodAssoc C (S × LieIdx N) (Gp × (S × LieIdx N) × Gp × (S × LieIdx N))) p) =
        (ψ₂ (fun r => (p2 p.1 r).1) • ((tl Nk p.2.1 p.2.2.1 * sD1 Sp (p2 p.1 0) p.2.2.1 p.2.2.2.1 * (tl Nk p.2.2.2.1 p.2.2.2.2 *
          sD1 Sp (p2 p.1 1) p.2.2.2.2 p.2.1)) * ln G (p2 p.1))) n := fun p n => by
    unfold LoopGauge.ghostSummand
    simp only [hp]
    rw [T3.smul_apply, hψ₂, T3.coefProd_five]
    refine congrArg₂ (· * ·) rfl (congrArg (fun y : T3 => y n) ?_)
    rw [← mul_assoc (_ * _) (tl Nk _ _) _]
    rfl
  have sg : Sm fun p : (C × (S × LieIdx N)) × (Gp × (S × LieIdx N) × Gp × (S × LieIdx N)) =>
      ψ₂ (fun r => (p2 p.1 r).1) • ((tl Nk p.2.1 p.2.2.1 * sD1 Sp (p2 p.1 0) p.2.2.1 p.2.2.2.1 * (tl Nk p.2.2.2.1 p.2.2.2.2 *
          sD1 Sp (p2 p.1 1) p.2.2.2.2 p.2.1)) * ln G (p2 p.1)) :=
    Sm.of_abs fun n => by
      have h := (hA.1 n).2.comp_injective (Equiv.prodAssoc C (S × LieIdx N) (Gp × (S × LieIdx N) × Gp × (S × LieIdx N))).injective
      exact h.congr fun p => congrArg abs (e1 p n)
  have fg : ∀ x : Fin 2 → S × LieIdx N, ∑' p : Gp × (S × LieIdx N) × Gp × (S × LieIdx N),
      ψ₂ (fun r => (x r).1) • ((tl Nk p.1 p.2.1 * sD1 Sp (x 0) p.2.1 p.2.2.1 * (tl Nk p.2.2.1 p.2.2.2 * sD1 Sp (x 1) p.2.2.2 p.1)) * ln G x) =
        ψ₂ (fun r => (x r).1) • (gg1 (sD1 Sp) (tl Nk) x * ln G x) := fun x => by
    have hh : Sm fun p : Gp × (S × LieIdx N) × Gp × (S × LieIdx N) => (tl Nk p.1 p.2.1 * sD1 Sp (x 0) p.2.1 p.2.2.1 * (tl Nk p.2.2.1 p.2.2.2 *
        sD1 Sp (x 1) p.2.2.2 p.1)) * ln G x := by
      have h := (hgh.one x).mul_left (ln G x)
      simpa only [mul_comm (ln G x)] using h
    rw [tsum_smul_T3 hh, (hgh.one x).summable.tsum_mul_right]
    rfl
  have sg' : Sm fun p => ψ₂ (fun r => (p2 p r).1) • (gg1 (sD1 Sp) (tl Nk) (p2 p) * ln G (p2 p)) := by
    have h := sg.iter
    have q : (fun p : C × (S × LieIdx N) => ∑' k : Gp × (S × LieIdx N) × Gp × (S × LieIdx N), ψ₂ (fun r => (p2 p r).1) • ((tl Nk k.1 k.2.1 *
        sD1 Sp (p2 p 0) k.2.1 k.2.2.1 * (tl Nk k.2.2.1 k.2.2.2 * sD1 Sp (p2 p 1) k.2.2.2 k.1)) * ln G (p2 p))) =
        fun p => ψ₂ (fun r => (p2 p r).1) • (gg1 (sD1 Sp) (tl Nk) (p2 p) * ln G (p2 p)) := funext fun p => fg (p2 p)
    exact (congrArg Sm q).mp h
  obtain ⟨cg, qg⟩ := cs_par (D := fun x => ψ₂ (fun r => (x r).1) • (gg1 (sD1 Sp) (tl Nk) x * ln G x)) p2 i2 (fun p => hC.zero p.1) r2 sg'
  have kg : ∀ n : Fin 3, Sp.toLoopGauge.ghostGraph ψ Nk Nk G n = (wqd cp ψ₂ (gg1 (sD1 Sp) (tl Nk)) (ln G)) n := fun n => by
    unfold LoopGauge.ghostGraph
    rw [← (Equiv.prodAssoc C (S × LieIdx N) (Gp × (S × LieIdx N) × Gp × (S × LieIdx N))).tsum_eq]
    refine (tsum_of_sm (n := n) sg fun p => e1 p n).trans (congrArg (fun y : T3 => y n) ?_)
    unfold wqd
    rw [qg, sg.tsum_prod]
    exact tsum_congr fun p => fg (p2 p)
  refine ⟨⟨cc, cq, cw, cd, cg⟩, fun n => ?_⟩
  show (1 / 2) * _ + (1 / 8) * _ - (1 / 2) * _ + (-(1 / 12) * _ + (1 / 2) * _) = _
  rw [sum_w hC hs cw n, sum_q hC cq n, kd n, kg n, sum_cub hC hψ hp cc n]
  unfold fC low
  simp only [T3.add_apply, T3.smul_apply]
  ring

end YMFlow.M3.Proofs.Ends
