module

public import SigmaModel.Proofs.Step.FormalContraction.OutputBounds
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds

/-!
# Uniform comparison for sides in a finite interval
L1943, L1986 and L6851. Earlier families may be read at one common larger
rate, and the smaller output rate is chosen independently of their bounds.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

private theorem smallOn_zero (g : StepGrid) (c : ℝ) (O : StepOps Lattice Lattice) :
    (O.sub O).SmallOn g Periods.plane Periods.plane c 0 := by
  constructor <;> constructor <;> intro x <;> simp [StepOps.sub]

/-- A uniform bound and comparison of the formal map at one output rate. -/
def MapBoundsAt (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (c' τ σ : ℝ) : Prop :=
  ∀ U : ℝ, 0 < U → ∃ L : ℝ, 0 < L ∧
    ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side → g.side ≤ Λ →
      ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
        O.IsAdapted 𝒞 g sym κ C ε ε' →
        ∀ a : PolyCoef, InBox (fun _ => τ) (fun _ => U) a →
          let R := formalStep (formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane)
          InBox (fun _ => σ) (fun _ => L) R.poly ∧
          |R.d₂|+|R.d₄|+|R.α|+|R.ζ| ≤ L ∧
          ∀ (O' : StepOps Lattice Lattice) (κ' : Lattice → ℝ) (C' : Lattice → Lattice → ℝ)
            (ε₁ ε₁' : EdgeCoef), O'.IsAdapted 𝒞 g sym κ' C' ε₁ ε₁' →
            ∀ (a' : PolyCoef) (t : ℝ), 0 ≤ t → InBox (fun _ => τ) (fun _ => U) a' →
              (O.sub O').SmallOn g Periods.plane Periods.plane c' t →
              InBox (fun _ => τ) (fun _ => t) (a-a') →
              let R' := formalStep (formalInput n 𝒞.c₀ sym g O' a' Periods.plane Periods.plane)
              InBox (fun _ => σ) (fun _ => L*t) (R.poly-R'.poly) ∧
              |R.α-R'.α|+|R.ζ-R'.ζ| ≤ L*t

theorem map_bounds_rate (hBounds : FormalBounds.Stmt) (𝒞 : StepClass)
    (n ℓ₀ Λ : ℕ) (c' c B : ℝ) (hc : 0 < c) (hcc' : c ≤ c') (hB : 1 ≤ B)
    (hKernel : ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side →
      g.side ≤ Λ → ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
          O.SmallOn g Periods.plane Periods.plane c B)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ δ → MapBoundsAt 𝒞 n ℓ₀ Λ c' τ σ := by
  have hρ (i : Fin (Λ+1)) := enlarged_series_bounds hBounds n i.val 𝒞.c₀ c B
    (fun _ => τ) hc hB (fun _ => hτ)
  choose ρ hρpos hρB using hρ
  let rates := Finset.univ.image (fun i : Fin (Λ+1) => ρ i/2)
  have hrates : rates.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let δ := rates.min' hrates
  have hδ : 0 < δ := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem rates hrates)
    change ρ i/2 = δ at hi
    rw [← hi]
    exact div_pos (hρpos i) (by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro σ hσ hσδ U hU
  have hσρ (i : Fin (Λ+1)) : σ ≤ ρ i/2 :=
    hσδ.trans (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hK (i : Fin (Λ+1)) := hρB i U hU
  choose K hKpos hKbound using hK
  let C := fun i => collectionConstant σ (ρ i)
  let L := fun i : Fin (Λ+1) => 1+2*K i+2*C i*K i+C i*(K i+4*C i*(K i)^2)
  let L' := 1+∑ i,L i
  have hL (i : Fin (Λ+1)) : 0 ≤ L i := by
    have hi := hKpos i
    have hc := collectionConstant_pos (σ := σ) (hρpos i)
    dsimp [L,C]
    positivity
  have hL' : 0 < L' := by
    change 0 < 1+∑ i,L i
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hL i]
  refine ⟨L',hL',?_⟩
  intro g sym hℓ₀ hℓ O κ C₀ ε ε' hO a ha
  let i : Fin (Λ+1) := ⟨g.side,by omega⟩
  have hLi : L i ≤ L' := by
    refine (Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ i)).trans ?_
    change (∑ j,L j) ≤ 1+∑ j,L j
    linarith
  have hs := hO.symm.imp id And.left
  have hs' : sym.Nonempty := by
    rcases hs with rfl|rfl <;> decide
  have hOg := hKernel g sym hℓ₀ hℓ O κ C₀ ε ε' hO
  have hOdata := hKbound i g sym hO.regular.grid.lawful rfl hs' O a hOg ha
  let I : FormalInput Lattice Lattice := ⟨n,g,Periods.plane,Periods.plane,O,𝒞.c₀,sym,a⟩
  have hI : formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane = I := by
    simp [formalInput, StepOps.fold_plane,I]
  have hzero := hOdata.2 O a 0 le_rfl hOg ha (smallOn_zero g c O)
    (by simpa using box_zero (fun _ => τ))
  have hout := output_of_series (I := I) (J := I) (hρpos i) hσ.le (hσρ i)
    (hKpos i) le_rfl rfl hOdata.1 hOdata.1 hzero
  dsimp only
  rw [hI]
  refine ⟨box_mono hout.1 (fun _ _ => hLi),hout.2.1.trans hLi,?_⟩
  intro O' κ' C' ε₁ ε₁' hO' a' t ht ha' hdiff hdiffA
  have hO'g := hKernel g sym hℓ₀ hℓ O' κ' C' ε₁ ε₁' hO'
  have hO'data := hKbound i g sym hO'.regular.grid.lawful rfl hs' O' a' hO'g ha'
  let J : FormalInput Lattice Lattice := ⟨n,g,Periods.plane,Periods.plane,O',𝒞.c₀,sym,a'⟩
  have hJ : formalInput n 𝒞.c₀ sym g O' a' Periods.plane Periods.plane = J := by
    simp [formalInput, StepOps.fold_plane,J]
  have hout := output_of_series (I := I) (J := J) (hρpos i) hσ.le (hσρ i)
    (hKpos i) ht rfl hOdata.1 hO'data.1
    (hOdata.2 O' a' t ht hO'g ha' (smallOn_rate_mono hdiff hcc') hdiffA)
  rw [hJ]
  exact ⟨box_mono hout.2.2.1 (fun _ _ => mul_le_mul_of_nonneg_right hLi ht),
    hout.2.2.2.trans (mul_le_mul_of_nonneg_right hLi ht)⟩

theorem class_uniform_smallOn (hCov : Covariance.Stmt) (𝒞 : StepClass) (hv : 𝒞.IsValid)
    (ℓ₀ Λ : ℕ) (c' cP BP : ℝ) (hc' : 0 < c') (hcP : 0 < cP) (hBP : 0 < BP)
    (hPred : ∀ (g : StepGrid), ℓ₀ ≤ g.side →
      ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
        O.IsRegularStep g 𝒞.A 𝒞.F 𝒞.c₀ 𝒞.c 𝒞.B κ C ε ε' →
        KernelLe (fun x Y => g.centreDist x Y/g.side) cP O.pred BP (BP*(g.side : ℝ)^2)) :
    ∃ c B : ℝ, 0 < c ∧ c ≤ c' ∧ 1 ≤ B ∧
      ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side → g.side ≤ Λ →
      ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
        O.IsAdapted 𝒞 g sym κ C ε ε' →
          O.SmallOn g Periods.plane Periods.plane c B := by
  have hside (i : Fin (Λ+1)) : ∃ c B : ℝ, 0 < c ∧ c ≤ c' ∧ 0 < B ∧
      ∀ (g : StepGrid), g.side = i.val → ℓ₀ ≤ g.side →
        ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
          (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
          O.IsRegularStep g 𝒞.A 𝒞.F 𝒞.c₀ 𝒞.c 𝒞.B κ C ε ε' →
          O.SmallOn g Periods.plane Periods.plane c B := by
    by_cases hi : 0 < i.val
    · obtain ⟨c,B,hc,hcc',hB,h⟩ := class_smallOn hCov 𝒞 hv cP BP hcP hBP
        i.val hi c' hc'
      refine ⟨c,B,hc,hcc',hB,?_⟩
      intro g hg hℓ O κ C ε ε' hO
      exact h g hg O κ C ε ε' hO (hPred g hℓ O κ C ε ε' hO)
    · refine ⟨c',1,hc',le_rfl,one_pos,?_⟩
      intro g hg _ O κ C ε ε' hO
      exact False.elim (hi (hg ▸ hO.grid.lawful.side_pos))
  choose c B hc hcc' hB h using hside
  let S := Finset.univ.image c
  have hS : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let c₁ := S.min' hS
  have hc₁ : 0 < c₁ := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    change c i = c₁ at hi
    rw [← hi]; exact hc i
  have hc_le (i : Fin (Λ+1)) : c₁ ≤ c i :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  let B₁ := 1+∑ i,B i
  have hB₁ : 1 ≤ B₁ := by
    change 1 ≤ 1+∑ i,B i
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => (hB i).le]
  refine ⟨c₁,B₁,hc₁,(hc_le ⟨0,by omega⟩).trans (hcc' _),hB₁,?_⟩
  intro g sym hℓ hΛ O κ C ε ε' hO
  let i : Fin (Λ+1) := ⟨g.side,by omega⟩
  have hBi : B i ≤ B₁ := by
    refine (Finset.single_le_sum (fun j _ => (hB j).le) (Finset.mem_univ i)).trans ?_
    change (∑ j,B j) ≤ 1+∑ j,B j
    linarith
  exact smallOn_bound_mono (smallOn_rate_mono (h i g rfl hℓ O κ C ε ε' hO.regular)
    (hc_le i)) hBi

end SigmaModel.FormalContraction
