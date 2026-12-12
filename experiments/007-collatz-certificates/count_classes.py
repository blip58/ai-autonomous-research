"""Independent reproduction of the Lean residue-certificate census."""
def count(s):
    period=1<<s
    covered=0
    for a in range(period):
        n=period+a
        x=n
        c=1
        for t in range(1,s+1):
            if x%2:
                c*=3
                x=(3*x+1)//2
            else:
                x//=2
            if c<(1<<t) and x+c<n+(1<<t):
                covered+=1
                break
    return covered
if __name__=="__main__":
    for s,expected in [(12,3870),(16,63422),(20,1021248)]:
        actual=count(s)
        assert actual==expected
        print(s,actual,1<<s)
