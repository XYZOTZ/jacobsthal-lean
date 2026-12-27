import DotJac20261227.DayTracePrefix170

open Finset
open scoped BigOperators
namespace DotJac20261227.CloudCleanStop177
open DotJac20261227.DayStopPolicy177 DotJac20261227.DayStateSemantics170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayTracePrefix170 DotJac20261227.DayVisitTrace170
open DotJac20261227.MorningStopTrace177
noncomputable section
open Classical

/-- If the whole prefix agrees with f, some selected prime stores f, and
no selected prime can mark a different fraction, the real first marked
prime stores f. This does not presuppose which selected prime is first. -/
theorem recordOK_of_clean {records:ℕ→Option Fraction} {A:ℕ→ℤ} {S:Finset ℕ}
    {f:Fraction} (hAll:∀ p∈S,agrees A f p)
    (hSome:∃ p∈S,records p=some f)
    (hClean:∀ p∈S,∀ g,records p=some g → agrees A g p → g=f) :
    recordOK records A S := by
  let U:=S.filter (fun p=>records p=some f)
  have hU:U.Nonempty:=by
    obtain ⟨p,hp,hr⟩:=hSome
    exact ⟨p,mem_filter.mpr ⟨hp,hr⟩⟩
  let p:=U.max' hU
  have hp: p∈U:=U.max'_mem hU
  obtain ⟨hpS,hpR⟩:=mem_filter.mp hp
  refine ⟨p,f,⟨hpS,hpR,hAll p hpS,?_⟩,hAll⟩
  intro q hq hgt g hmark
  have hgf:=hClean q hq g hmark.1 hmark.2
  subst g
  have hqU:q∈U:=mem_filter.mpr ⟨hq,hmark.1⟩
  exact (not_lt_of_ge (U.le_max' q hqU)) hgt

/-- The actual source rule must stop on any such clean shape prefix.
It does not require a separate condition about future selected primes. -/
theorem clean_shape_stops (Y:ℕ) (lam z δ α₁ α₂ α₃:ℝ) (A:ℕ→ℤ)
    (S Q:Finset ℕ) (f:Fraction)
    (hshape:sourceShape Y lam z δ α₁ α₂ S)
    (hAll:∀ p∈S,agrees A f p)
    (hSome:∃ p∈S,primeRecord (Real.log z) δ α₃ Y A p=some f)
    (hClean:∀ p∈S,∀ g,primeRecord (Real.log z) δ α₃ Y A p=some g → agrees A g p → g=f) :
    sourceStop Y lam z δ α₁ α₂ α₃ A S Q=true := by
  exact decide_eq_true ⟨hshape,recordOK_of_clean hAll hSome hClean⟩

/-- A genuine internal (nonterminal) outer visit cannot have passed such a
clean prefix, including the full current selected path. This connects
the arithmetic record argument to actual first-stop execution. -/
theorem internal_trace_no_clean_prefix (Y:ℕ) (lam z δ α₁ α₂ α₃:ℝ) (A:ℕ→ℤ)
    (rows:Rows) (hrows:∀ s Q,rows s Q⊆Q) (fuel:ℕ) (all:Finset ℕ) {a:State}
    (ha:a∈visit (sourceStop Y lam z δ α₁ α₂ α₃ A) rows false fuel ∅ all true) :
    let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
    ∀ path:List ℕ,follows stop rows (∅,all,true) path a →
    ∀ k≤path.length,∀ f:Fraction,
      let S:=(path.take k).toFinset
      sourceShape Y lam z δ α₁ α₂ S →
      (∀ p∈S,agrees A f p) →
      (∃ p∈S,primeRecord (Real.log z) δ α₃ Y A p=some f) →
      (∀ p∈S,∀ g,primeRecord (Real.log z) δ α₃ Y A p=some g → agrees A g p → g=f) →
      False := by
  dsimp only
  let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
  intro path hTrace k hk f hShape hAll hSome hClean
  let b:=afterPath (∅,all,true) (path.take k)
  let S:=(path.take k).toFinset
  have hSel:b.1=S:=prefix_selection stop rows all a path hTrace k
  have hStop:stop b.1 b.2.1=true:=by
    rw [hSel]
    exact clean_shape_stops Y lam z δ α₁ α₂ α₃ A S b.2.1 f hShape hAll hSome hClean
  have hb:b∈visit stop rows false fuel ∅ all true:=by
    rcases lt_or_eq_of_le hk with hlt|he
    · have hFuel:path.length≤fuel:=by
        have hcard: path.length=a.1.card:=root_trace_card stop rows hrows all a path hTrace
        -- More directly, the existing trace of a has depth at most fuel;
        -- root trace length equals selected size, and actual visit bound.
        obtain ⟨path',hl',htr',_⟩:=(visit_iff_trace stop rows false fuel ∅ all true a).mp ha
        rw [hcard,←root_trace_card stop rows hrows all a path' htr']
        exact hl'
      exact proper_prefix_internal stop rows fuel all a path hTrace hFuel k hlt
    · have hEq:b=a:=by
        unfold b
        rw [he,List.take_length]
        exact (follows_end stop rows (∅,all,true) a path hTrace).symm
      rwa [hEq]
  have heven:b.1.card%2=0:=source_stop_even hStop
  have hParity: b.2.2=true:=by rw [(visited_state stop rows hrows false fuel all hb).2.2];simp [heven]
  obtain ⟨_path',_,_,hHalt⟩:=(visit_iff_trace stop rows false fuel ∅ all true b).mp hb
  simp [haltState,halted,hParity,hStop] at hHalt

#print axioms recordOK_of_clean
#print axioms clean_shape_stops
#print axioms internal_trace_no_clean_prefix
end
end DotJac20261227.CloudCleanStop177
