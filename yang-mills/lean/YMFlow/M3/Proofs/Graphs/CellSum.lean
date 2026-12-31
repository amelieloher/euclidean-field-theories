module

public import YMFlow.M3.Proofs.Graphs.Contr
public import YMFlow.M3.Proofs.Graphs.Abs

/-!
# x.graphs, stage 7a: sums over one coarse cell

`cS F` is the sum of `F (i, y)` over the labels `i` of the coarse cell and over `y`. The value of a graph on the fine lattice is such a
sum (`val_of`), and the factors of a vertex are read off from its slots (`vert_ev`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The sum over the cell -/

/-- The labels of the coarse cell. -/
abbrev CT (K : Construction N ε) : Type := (Dir → Fin K.b) × Dir × LieIdx N

/-- The label of a point of the cell. -/
def cl (K : Construction N ε) (p : CT K) : FLab N := ((fun i => ((p.1 i : ℕ) : ℤ), p.2.1), p.2.2)

theorem cl_inj (K : Construction N ε) : Function.Injective (cl K) := by
  rintro ⟨a, μ, α⟩ ⟨b, ν, β⟩ h
  have h1 := congrArg Prod.fst (congrArg Prod.fst h)
  have h2 : μ = ν := congrArg Prod.snd (congrArg Prod.fst h)
  have h3 : α = β := congrArg Prod.snd h
  subst h2 h3
  refine congrArg (fun a => (a, μ, α)) (funext fun i => Fin.ext ?_)
  have h4 : ((a i : ℕ) : ℤ) = ((b i : ℕ) : ℤ) := congrFun h1 i
  exact_mod_cast h4

theorem cl_cell (K : Construction N ε) (p : CT K) : YMFlow.Lib.Misc.cellOf K.b (cl K p).1.1 = 0 :=
  (inCell_iff (YMFlow.Lib.Misc.K_b_pos K) _).1 fun i => ⟨Int.natCast_nonneg _, by
    show ((p.1 i : ℕ) : ℤ) < _; exact_mod_cast (p.1 i).2⟩

theorem cl_surj (K : Construction N ε) (i : FLab N) (h : YMFlow.Lib.Misc.cellOf K.b i.1.1 = 0) : ∃ p, cl K p = i := by
  have h1 := (inCell_iff (YMFlow.Lib.Misc.K_b_pos K) _).2 h
  refine ⟨(fun r => ⟨(i.1.1 r).toNat, ?_⟩, i.1.2, i.2), Prod.ext (Prod.ext (funext fun r => ?_) rfl) rfl⟩
  · have := h1 r; omega
  · exact Int.toNat_of_nonneg (h1 r).1

/-- The sum over the cell and the other labels. -/
def cS {Y : Type} (K : Construction N ε) (F : FLab N × Y → T3) : T3 := ∑' p : CT K × Y, F (cl K p.1, p.2)

/-- The sums over the other labels converge absolutely. -/
def IS {Y : Type} (F : FLab N × Y → T3) : Prop := ∀ i, Sm fun y => F (i, y)

section

variable {Y Z : Type} (K : Construction N ε)

theorem cS_iter {F : FLab N × Y → T3} (h : IS F) : cS K F = ∑ p, ∑' y, F (cl K p, y) :=
  tsum_fin_prod (f := fun p : CT K × Y => F (cl K p.1, p.2)) fun p => h (cl K p)

theorem cS_congr {F : FLab N × Y → T3} {F' : FLab N × Z → T3} (h : IS F) (h' : IS F') (e : ∀ i, ∑' y, F (i, y) = ∑' z, F' (i, z)) :
    cS K F = cS K F' := by
  rw [cS_iter K h, cS_iter K h']
  exact Finset.sum_congr rfl fun p _ => e _

theorem IS.add {F F' : FLab N × Y → T3} (h : IS F) (h' : IS F') : IS fun p => F p + F' p := fun i => (h i).add (h' i)

theorem cS_add {F F' : FLab N × Y → T3} (h : IS F) (h' : IS F') : cS K (fun p => F p + F' p) = cS K F + cS K F' := by
  rw [cS_iter K h, cS_iter K h', cS_iter K (h.add h'), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => (h _).summable.tsum_add (h' _).summable

theorem cS_neg (F : FLab N × Y → T3) : cS K (fun p => -F p) = -cS K F := tsum_neg

theorem cS_smul (r : ℝ) {F : FLab N × Y → T3} (h : IS F) : cS K (fun p => r • F p) = r • cS K F := by
  have hs : Sm fun p : CT K × Y => F (cl K p.1, p.2) := sm_fin_prod fun p => h (cl K p)
  refine T3.ext fun n => ?_
  unfold cS
  rw [T3.tsum_apply (hs.smul r).summable]
  refine Eq.trans ?_ (congrArg (fun x => r * x) (T3.tsum_apply hs.summable n).symm)
  exact tsum_mul_left

end

/-! ## The value of a graph -/

theorem val_of {Y : Type} {K : Construction N ε} {W0 W1 : LocalAction N c Cj} {H : HaarChart N} {X : Lie N} [Nontrivial (CV N)]
    {GG : FLab N → FLab N → T3} {n m : ℕ} {Γ : VacGraph n m} (s : Fin m) (E : FLab N × Y ≃ (Fin m → FLab N)) (hE : ∀ p, E p s = p.1)
    {F : FLab N × Y → T3} (hF : IS F) (h : ∀ p, gs (mV K W0 W1 H X) GG Γ (E p) = F p) : val GG K W0 W1 H X Γ s = cS K F := by
  let f : (Fin m → FLab N) → T3 := fun ℓ => if YMFlow.Lib.Misc.cellOf K.b (ℓ s).1.1 = 0 then gs (mV K W0 W1 H X) GG Γ ℓ else 0
  let j : CT K × Y → (Fin m → FLab N) := fun p => E (cl K p.1, p.2)
  have hj : Function.Injective j := fun p q r => by
    have := E.injective r
    exact Prod.ext (cl_inj K (congrArg Prod.fst this)) (congrArg (fun z : FLab N × Y => z.2) this)
  have hfj : ∀ p, f (j p) = F (cl K p.1, p.2) := fun p => by
    refine (if_pos ?_).trans (h _)
    show YMFlow.Lib.Misc.cellOf K.b (E (cl K p.1, p.2) s).1.1 = 0
    rw [hE]; exact cl_cell K _
  have h0 : ∀ ℓ, ℓ ∉ Set.range j → f ℓ = 0 := fun ℓ q => if_neg fun r => q (by
    obtain ⟨p, hp⟩ := cl_surj K _ r
    refine ⟨(p, (E.symm ℓ).2), E.symm.injective ?_⟩
    show E.symm (E _) = _
    rw [Equiv.symm_apply_apply]
    refine Prod.ext (hp.trans ?_) rfl
    rw [← hE, Equiv.apply_symm_apply])
  have hs : Sm f := by
    refine (hj.summable_iff fun ℓ q => ?_).1 ?_
    · rw [h0 ℓ q, n3_zero]
    · exact (sm_fin_prod (f := fun p : CT K × Y => F (cl K p.1, p.2)) fun p => hF (cl K p)).congr fun p => by
        show n3 _ = n3 (f (j p)); rw [hfj]
  have e1 : ∑' ℓ, f ℓ = cS K F := by
    rw [← hj.tsum_eq fun ℓ q => by_contra fun r => q (h0 ℓ r)]
    exact tsum_congr hfj
  rw [← e1]
  let E' : (Fin m → Link ℤ) × (Fin m → LieIdx N) ≃ (Fin m → FLab N) :=
    ⟨fun p s => (p.1 s, p.2 s), fun ℓ => (fun s => (ℓ s).1, fun s => (ℓ s).2), fun _ => rfl, fun _ => rfl⟩
  have h2 := hs.comp_inj E'.injective
  rw [← E'.tsum_eq, h2.tsum_prod]
  refine tsum_congr fun e => ?_
  rw [tsum_fintype]
  by_cases q : YMFlow.Lib.Misc.cellOf K.b (e s).1 = 0
  · rw [if_pos q]
    exact Finset.sum_congr rfl fun α _ => (if_pos q).symm
  · rw [if_neg q]
    exact (Finset.sum_eq_zero fun α _ => if_neg q).symm

/-! ## The factors of the canonical graphs -/

theorem vert_ev {Λ : Type} {n m d : ℕ} (V : (d : ℕ) → (Fin d → Λ) → T3) (Γ : VacGraph n m) (v : Fin n) (τ : Fin d → Fin m)
    (hd : Γ.deg v = d) (hτ : StrictMono τ) (h : ∀ r, Γ.vert (τ r) = v) (ℓ : Fin m → Λ) :
    (V (Γ.deg v) fun r => ℓ (Γ.slots v r)) = V d fun r => ℓ (τ r) := by
  subst hd
  have e : τ = Γ.slots v :=
    Finset.orderEmbOfFin_unique (s := Finset.univ.filter fun s => Γ.vert s = v) rfl (fun r => Finset.mem_filter.2 ⟨Finset.mem_univ _, h r⟩) hτ
  rw [e]

section

variable {Λ : Type} (V : VFam Λ) (L : Λ → Λ → T3)

theorem ln2 (ℓ : Fin 2 → Λ) : (∏ s, if s < p2 s then L (ℓ s) (ℓ (p2 s)) else 1) = L (ℓ 0) (ℓ 1) := by
  rw [Fin.prod_univ_two, if_pos (by decide), if_neg (by decide), mul_one]; rfl

theorem ln4 (ℓ : Fin 4 → Λ) : (∏ s, if s < p4 s then L (ℓ s) (ℓ (p4 s)) else 1) = L (ℓ 0) (ℓ 1) * L (ℓ 2) (ℓ 3) := by
  rw [Fin.prod_univ_four, if_pos (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide), mul_one, mul_one]; rfl

theorem ln6 (ℓ : Fin 6 → Λ) : (∏ s, if s < p6 s then L (ℓ s) (ℓ (p6 s)) else 1) =
    L (ℓ 0) (ℓ 1) * L (ℓ 2) (ℓ 3) * L (ℓ 4) (ℓ 5) := by
  rw [Fin.prod_univ_six, if_pos (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide), if_pos (by decide),
    if_neg (by decide), mul_one, mul_one, mul_one]; rfl

theorem eta1 (ℓ : Fin 1 → Λ) : ℓ = ![ℓ 0] := funext fun r => by fin_cases r; rfl
theorem eta4 (ℓ : Fin 4 → Λ) : ℓ = ![ℓ 0, ℓ 1, ℓ 2, ℓ 3] := funext fun r => by fin_cases r <;> rfl

theorem g12 (i : VKind) (ℓ : Fin 2 → Λ) : gs V L (![i], 0, p2) ℓ = V i 2 ![ℓ 0, ℓ 1] * L (ℓ 0) (ℓ 1) := by
  refine congrArg₂ _ ?_ (ln2 L ℓ)
  rw [Fin.prod_univ_one]
  exact (vert_ev (V i) (![i], 0, p2) 0 id rfl strictMono_id (fun _ => rfl) ℓ).trans (congrArg _ (Lib.Misc.fin2_eta _))

theorem g14 (ℓ : Fin 4 → Λ) : gs V L (![.phi], 0, p4) ℓ = V .phi 4 ![ℓ 0, ℓ 1, ℓ 2, ℓ 3] * (L (ℓ 0) (ℓ 1) * L (ℓ 2) (ℓ 3)) := by
  refine congrArg₂ _ ?_ (ln4 L ℓ)
  rw [Fin.prod_univ_one]
  exact (vert_ev (V .phi) (![.phi], 0, p4) 0 id rfl strictMono_id (fun _ => rfl) ℓ).trans (congrArg _ (eta4 _))

theorem g22 (i j : VKind) (ℓ : Fin 2 → Λ) : gs V L (![i, j], ![0, 1], p2) ℓ = V i 1 ![ℓ 0] * V j 1 ![ℓ 1] * L (ℓ 0) (ℓ 1) := by
  refine congrArg₂ _ ?_ (ln2 L ℓ)
  rw [Fin.prod_univ_two]
  exact congrArg₂ _ ((vert_ev (V i) (![i, j], ![0, 1], p2) 0 ![0] rfl (by decide) (fun r => by fin_cases r; rfl) ℓ).trans (congrArg _ (eta1 _)))
    ((vert_ev (V j) (![i, j], ![0, 1], p2) 1 ![1] rfl (by decide) (fun r => by fin_cases r; rfl) ℓ).trans (congrArg _ (eta1 _)))

theorem g24 (i : VKind) (ℓ : Fin 4 → Λ) : gs V L (![.phi, i], ![0, 0, 0, 1], p4) ℓ =
    V .phi 3 ![ℓ 0, ℓ 1, ℓ 2] * V i 1 ![ℓ 3] * (L (ℓ 0) (ℓ 1) * L (ℓ 2) (ℓ 3)) := by
  refine congrArg₂ _ ?_ (ln4 L ℓ)
  rw [Fin.prod_univ_two]
  exact congrArg₂ _ ((vert_ev (V .phi) (![.phi, i], ![0, 0, 0, 1], p4) 0 ![0, 1, 2] rfl (by decide) (fun r => by fin_cases r <;> rfl) ℓ).trans
    (congrArg _ (Lib.LatticeSym.iter3_fin3 _))) ((vert_ev (V i) (![.phi, i], ![0, 0, 0, 1], p4) 1 ![3] rfl (by decide) (fun r => by fin_cases r; rfl) ℓ).trans (congrArg _ (eta1 _)))

theorem g26t (ℓ : Fin 6 → Λ) : gs V L (R26 true) ℓ =
    V .phi 3 ![ℓ 0, ℓ 2, ℓ 4] * V .phi 3 ![ℓ 1, ℓ 3, ℓ 5] * (L (ℓ 0) (ℓ 1) * L (ℓ 2) (ℓ 3) * L (ℓ 4) (ℓ 5)) := by
  refine congrArg₂ _ ?_ (ln6 L ℓ)
  rw [Fin.prod_univ_two]
  exact congrArg₂ _ ((vert_ev (V .phi) (R26 true) 0 ![0, 2, 4] rfl (by decide) (by decide) ℓ).trans (congrArg _ (Lib.LatticeSym.iter3_fin3 _)))
    ((vert_ev (V .phi) (R26 true) 1 ![1, 3, 5] rfl (by decide) (by decide) ℓ).trans (congrArg _ (Lib.LatticeSym.iter3_fin3 _)))

theorem g26f (ℓ : Fin 6 → Λ) : gs V L (R26 false) ℓ =
    V .phi 3 ![ℓ 0, ℓ 1, ℓ 2] * V .phi 3 ![ℓ 3, ℓ 4, ℓ 5] * (L (ℓ 0) (ℓ 1) * L (ℓ 2) (ℓ 3) * L (ℓ 4) (ℓ 5)) := by
  refine congrArg₂ _ ?_ (ln6 L ℓ)
  rw [Fin.prod_univ_two]
  exact congrArg₂ _ ((vert_ev (V .phi) (R26 false) 0 ![0, 1, 2] rfl (by decide) (by decide) ℓ).trans (congrArg _ (Lib.LatticeSym.iter3_fin3 _)))
    ((vert_ev (V .phi) (R26 false) 1 ![3, 4, 5] rfl (by decide) (by decide) ℓ).trans (congrArg _ (Lib.LatticeSym.iter3_fin3 _)))

end

end YMFlow.M3.Proofs.Graphs
