module

public import YMFlow.M3.Proofs.Annulus.GConf

/-!
# l.annulus, helper: the ghost graph as a sum over configurations (B:982)

`𝒟_i(k,φ')` vanishes unless `k = i` (as links) and `φ'` sits at an end of `i` (`vert_zero`), so the terms of
the ghost graph are those of the configurations `gcfg` (`ghost_supp`), and for summable terms
`Σ_p = Σ_{a,d,b',b}Σ_v ψ(m_i - m_j)[tⁿ]gLoop` (`ghost_split`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ}

lemma vert_zero (X : Lie N) (i k : FLab N) (φ : GLab N) (h : ¬(k.1 = i.1 ∧ (i.1.1 = φ.1 ∨ i.1.tgt = φ.1))) :
    (Dker X ![i]).entFG k φ = 0 := by
  funext n
  rw [YMFlow.Lib.Taylor.Dker_eq]
  have : YMFlow.Lib.Taylor.dF X (List.ofFn fun m => YMFlow.Lib.Taylor.dirOf (![i] m)) k φ = fun _ => 0 := by
    funext t
    show YMFlow.Lib.Taylor.Gd X t φ.1 (lieBasis N φ.2) k.1 k.2 [(i.1, lieBasis N i.2)] = 0
    rw [Gd_one_P]
    split_ifs with hk
    · have hP : Pv X t k.1 φ.1 = 0 := by
        have h1 : ¬ k.1.1 = φ.1 := fun e => h ⟨hk, Or.inl (hk ▸ e)⟩
        have h2 : ¬ k.1.tgt = φ.1 := fun e => h ⟨hk, Or.inr (hk ▸ e)⟩
        simp [Pv, h1, h2]
      have h0 : matAct (0 : LieEnd N) (lieBasis N φ.2) = 0 := by simp [matAct]
      have hb : br (lieBasis N i.2) (0 : Lie N) = 0 := lie_ext (by rw [br_mat, mat_zero]; simp)
      rw [hP, h0, hb, inner_zero_right, mul_zero]
    · rfl
  rw [this]
  exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun n

lemma coefProd_five_zero2 (f g h k l : Fin 3 → ℝ) (hg : g = 0) (n : Fin 3) : coefProd ![f, g, h, k, l] n = 0 := by
  rw [YMFlow.Lib.Ward.T3.coefProd_five, hg]
  have : T3.mk (0 : Fin 3 → ℝ) = 0 := rfl
  rw [this]; simp

lemma coefProd_five_zero4 (f g h k l : Fin 3 → ℝ) (hk : k = 0) (n : Fin 3) : coefProd ![f, g, h, k, l] n = 0 := by
  rw [YMFlow.Lib.Ward.T3.coefProd_five, hk]
  have : T3.mk (0 : Fin 3 → ℝ) = 0 := rfl
  rw [this]; simp

/-- The index of the configurations. -/
abbrev GCfg (N : ℕ) : Type :=
  ((Dir × Dir × Bool × Bool) × Pt ℤ) × (LieIdx N × LieIdx N × LieIdx N × LieIdx N × LieIdx N × LieIdx N)

def gmap (q : GCfg N) : (Dir × LieIdx N) × FLab N × GLab N × FLab N × GLab N × FLab N :=
  gcfg q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2

lemma endp_inj (e : Link ℤ) {b b' : Bool} (h : endp e b = endp e b') : b = b' := by
  have h0 := YMFlow.Lib.Misc.tgt_ne e
  cases b <;> cases b' <;> simp_all [endp]

lemma gmap_injective : Function.Injective (gmap (N := N)) := by
  intro q q' h
  obtain ⟨⟨⟨a, d, b', b⟩, v⟩, γ, δ, α₁, β₁, α₂, β₂⟩ := q
  obtain ⟨⟨⟨a', d', c', c⟩, v'⟩, γ', δ', α₁', β₁', α₂', β₂'⟩ := q'
  simp only [gmap, gcfg, Prod.mk.injEq] at h
  obtain ⟨⟨ha, hγ⟩, ⟨⟨hv, hd⟩, hδ⟩, ⟨hb, hα₁⟩, ⟨-, hβ₁⟩, ⟨hb', hα₂⟩, -, hβ₂⟩ := h
  subst ha hγ hv hd hδ hα₁ hβ₁ hα₂ hβ₂
  rw [endp_inj _ hb, endp_inj _ hb']

lemma endp_of (e : Link ℤ) (x : Pt ℤ) (h : e.1 = x ∨ e.tgt = x) : endp e (decide (x = e.tgt)) = x := by
  rcases h with h | h
  · have : ¬ x = e.tgt := fun h' => YMFlow.Lib.Misc.tgt_ne e (h.trans h')
    simp [endp, this, h]
  · simp [endp, h.symm]

/-- **The terms of the ghost graph sit on the configurations.** -/
lemma ghost_supp (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ))
    (n : Fin 3) (p : (Dir × LieIdx N) × FLab N × GLab N × FLab N × GLab N × FLab N)
    (hp : (oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF n p ≠ 0) : p ∈ Set.range gmap := by
  obtain ⟨c, j, φ, k, φ', l⟩ := p
  have hi : k.1 = (cellF c).1 ∧ ((cellF c).1.1 = φ'.1 ∨ (cellF c).1.tgt = φ'.1) := by
    by_contra hc
    exact hp (by
      simp only [LoopGauge.ghostSummand, oneLatticeG]
      rw [coefProd_five_zero2 _ _ _ _ _ (vert_zero X _ _ _ hc), mul_zero])
  have hj : l.1 = j.1 ∧ (j.1.1 = φ.1 ∨ j.1.tgt = φ.1) := by
    by_contra hc
    exact hp (by
      simp only [LoopGauge.ghostSummand, oneLatticeG]
      rw [coefProd_five_zero4 _ _ _ _ _ (vert_zero X _ _ _ hc), mul_zero])
  refine ⟨(((c.1, j.1.2, decide (φ'.1 = (cellF c).1.tgt), decide (φ.1 = j.1.tgt)), j.1.1),
    (c.2, j.2, φ.2, k.2, φ'.2, l.2)), ?_⟩
  simp only [gmap, gcfg]
  have e1 : endp ((0 : Pt ℤ), c.1) (decide (φ'.1 = (cellF c).1.tgt)) = φ'.1 := endp_of (cellF c).1 φ'.1 hi.2
  have e2 : endp (j.1.1, j.1.2) (decide (φ.1 = j.1.tgt)) = φ.1 := endp_of j.1 φ.1 hj.2
  rw [e1, e2]
  obtain ⟨hk, -⟩ := hi
  obtain ⟨hl, -⟩ := hj
  have hk' : ((0 : Pt ℤ), c.1) = k.1 := hk.symm
  rw [hk']
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext hl.symm rfl)))))

end YMFlow.M3.Proofs.Annulus

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ}

lemma sum_col6 {M : Type} [AddCommMonoid M] (f : LieIdx N → LieIdx N → LieIdx N → LieIdx N → LieIdx N → LieIdx N → M) :
    ∑ c : LieIdx N × LieIdx N × LieIdx N × LieIdx N × LieIdx N × LieIdx N,
        f c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 =
      ∑ γ, ∑ δ, ∑ α₁, ∑ β₁, ∑ α₂, ∑ β₂, f γ δ α₁ β₁ α₂ β₂ := by
  simp only [Fintype.sum_prod_type]

/-- **The ghost graph by configurations**: for absolutely summable terms,
`Σ_p = Σ_{(a,d,b',b)}Σ_v ψ(m_i - m_j)[tⁿ]gLoop`. -/
theorem ghost_splitR (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ))
    (hR : LoopRot X N₁ N₂ G) (n : Fin 3)
    (hs : Summable fun p => |(oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF n p|) :
    (∀ s : Dir × Dir × Bool × Bool, Summable fun v : Pt ℤ =>
      ψ (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) * tT (gLoop X N₁ N₂ G s.1 s.2.1 s.2.2.1 s.2.2.2 v) n) ∧
    ∑' p, (oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF n p =
      ∑ s : Dir × Dir × Bool × Bool, ∑' v : Pt ℤ,
        ψ (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) * tT (gLoop X N₁ N₂ G s.1 s.2.1 s.2.2.1 s.2.2.2 v) n := by
  set f := fun p => (oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF n p
  have hsupp : Function.support f ⊆ Set.range gmap := fun p hp => ghost_supp X ψ N₁ N₂ G n p hp
  have hs' : Summable (f ∘ gmap) := hs.of_abs.comp_injective gmap_injective
  have e1 : ∑' p, f p = ∑' q, f (gmap q) := (gmap_injective.tsum_eq hsupp).symm
  have hcol : ∀ sv : (Dir × Dir × Bool × Bool) × Pt ℤ, ∑' c, f (gmap (sv, c)) =
      ψ (midpt ((0 : Pt ℤ), sv.1.1) - midpt (sv.2, sv.1.2.1)) *
        tT (gLoop X N₁ N₂ G sv.1.1 sv.1.2.1 sv.1.2.2.1 sv.1.2.2.2 sv.2) n := fun sv => by
    rw [tsum_fintype]
    rw [← gconfR X ψ N₁ N₂ G hR]
    exact sum_col6 (fun γ δ α₁ β₁ α₂ β₂ => f (gcfg sv.1.1 sv.1.2.1 sv.1.2.2.1 sv.1.2.2.2 sv.2 γ δ α₁ β₁ α₂ β₂))
  have e2 : ∑' q, f (gmap q) = ∑' sv, ∑' c, f (gmap (sv, c)) :=
    hs'.tsum_prod' fun sv => (hasSum_fintype _).summable
  have hS : Summable fun sv : (Dir × Dir × Bool × Bool) × Pt ℤ => ∑' c, f (gmap (sv, c)) := hs'.prod
  simp only [hcol] at hS e2
  refine ⟨fun s => hS.prod_factor s, ?_⟩
  rw [e1, e2, hS.tsum_prod' fun s => hS.prod_factor s, tsum_fintype]

theorem ghost_split (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ))
    (h₂ : N₂.CommColourX X) (hG : G.CommColourX X) (n : Fin 3)
    (hs : Summable fun p => |(oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF n p|) :
    (∀ s : Dir × Dir × Bool × Bool, Summable fun v : Pt ℤ =>
      ψ (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) * tT (gLoop X N₁ N₂ G s.1 s.2.1 s.2.2.1 s.2.2.2 v) n) ∧
    ∑' p, (oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF n p =
      ∑ s : Dir × Dir × Bool × Bool, ∑' v : Pt ℤ,
        ψ (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) * tT (gLoop X N₁ N₂ G s.1 s.2.1 s.2.2.1 s.2.2.2 v) n :=
  ghost_splitR X ψ N₁ N₂ G (Or.inl ⟨h₂, hG⟩) n hs

end YMFlow.M3.Proofs.Annulus
